// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Strategy (written from scratch for this entry):
//   1. Exact line solving: for each row/column, a forward/backward dynamic
//      program over the clue's blocks finds every cell that is the same in
//      all placements consistent with the cells already known, and fixes it.
//      Lines are re-solved until a fixed point.
//   2. Probing: when line solving stalls, every unknown cell is tried both
//      ways (with line solving on the trial copy); a value that contradicts
//      is ruled out, and cells both trials agree on are fixed. This is what
//      cracks the mid-size puzzles, where line solving alone leaves almost
//      every cell unknown yet a single trial cascades.
//   3. Search: when probing stalls too, branch on the most constrained
//      line (fewest consistent placements) and try each of its placements
//      in turn, probing again after every choice; if every line still has
//      many placements, branch on a single cell of the most constrained
//      line.
//   4. All work is bounded by a deterministic counter of line solves (never
//      by the wall clock), so two runs write byte-identical outputs. Work
//      is budgeted per instance by size: the four large puzzles share the
//      run's budget fairly (140k each), and a large puzzle propagation
//      leaves almost untouched skips the full probe (it costs ~115k and
//      settles almost nothing) so its whole share goes to searching.
//   5. A puzzle left unsolved when its budget runs out is still answered
//      in the stated format (unknown cells written empty), so every
//      instance is always answered.
//
// Input:  /input/<id>/puzzle.txt (or $MAKEFUN_INPUT_DIR), one puzzle per id.
// Output: /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR), '#' filled,
//         '.' empty, one line per row.
// Node 22, standard library only, no network, no clock reads.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budget (counted in line solves) for the whole run, and the per-size
// budgets for one instance. Calibrated locally so the 10-instance set stays
// well inside 60s on 1 CPU: the observed rate is ~20k line solves a
// second, so the whole run is capped near 650k (about 30s worst case).
const TOTAL_WORK_BUDGET = 650000;

let work = 0; // line solves spent in this run
let workLimit = TOTAL_WORK_BUDGET; // line solves allowed for the current instance
let propChanged = 0; // cells the last propagate() call changed (for probing)

/** Parse puzzle.txt: "<W> <H>", then H row clues, then W column clues. "0" = []. */
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---- Reusable scratch buffers (single-threaded; no re-entrant use). ----
const scratch = {
  emptyBefore: new Int32Array(0),
  filledBefore: new Int32Array(0),
  f: new Uint8Array(0),
  b: new Uint8Array(0),
  canEmpty: new Uint8Array(0),
  fillMark: new Int32Array(0),
  rowBuf: new Int8Array(0),
  rowOut: new Int8Array(0),
  colBuf: new Int8Array(0),
  colOut: new Int8Array(0),
};
function ensureScratch(L, k) {
  if (scratch.emptyBefore.length < L + 1) {
    scratch.emptyBefore = new Int32Array(L + 1);
    scratch.filledBefore = new Int32Array(L + 1);
    scratch.canEmpty = new Uint8Array(L);
    scratch.fillMark = new Int32Array(L + 1);
  }
  if (scratch.f.length < (k + 1) * (L + 1)) scratch.f = new Uint8Array((k + 1) * (L + 1));
  if (scratch.b.length < (k + 1) * (L + 2)) scratch.b = new Uint8Array((k + 1) * (L + 2));
}

/**
 * Solve one line exactly. `cells` holds UNKNOWN/FILLED/EMPTY for the line,
 * `clue` its block lengths. Writes the forced value of every cell into
 * `out` (cells that may be either way stay UNKNOWN). Returns false when no
 * placement of the blocks is consistent with the known cells.
 *
 * Forward table f[j][i]: blocks 0..j-1 fit inside prefix [0, i).
 * Backward table b[j][i]: blocks j..k-1 fit inside suffix [i, L).
 */
function solveLine(cells, clue, out) {
  const L = cells.length;
  const k = clue.length;
  ensureScratch(L, k);
  const { emptyBefore, filledBefore, f, b, canEmpty, fillMark } = scratch;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const hasEmpty = (a, bnd) => emptyBefore[bnd] - emptyBefore[a] > 0;
  const hasFilled = (a, bnd) => filledBefore[bnd] - filledBefore[a] > 0;

  const W1 = L + 1;
  for (let i = 0; i <= L; i++) f[i] = hasFilled(0, i) ? 0 : 1;
  // Boundary: no block fits in the empty prefix [0, 0). (The scratch tables
  // are reused across calls, so every cell the loops below do not write
  // must be set explicitly; stale values here silently un-force cells.)
  for (let j = 1; j <= k; j++) f[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      // Cell i-1 stays empty: first j blocks fit in [0, i-1).
      if (cells[i - 1] !== FILLED && f[base + i - 1]) ok = 1;
      // Block j-1 ends exactly at i.
      const s = i - len;
      if (!ok && s >= 0 && !hasEmpty(s, i)) {
        if (j === 1) ok = f[s] ? 1 : 0;
        else if (s >= 1 && cells[s - 1] !== FILLED && f[prev + s - 1]) ok = 1;
      }
      f[base + i] = ok;
    }
  }
  if (!f[k * W1 + L]) return false;

  const W2 = L + 2;
  for (let i = 0; i <= L; i++) b[k * W2 + i] = hasFilled(i, L) ? 0 : 1;
  // Boundary: a non-empty block list never fits in the empty suffix [L, L).
  for (let j = 0; j < k; j++) b[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      // Cell i stays empty: blocks j..k-1 fit in [i+1, L).
      if (cells[i] !== FILLED && b[base + i + 1]) ok = 1;
      // Block j starts exactly at i.
      const e = i + len;
      if (!ok && e <= L && !hasEmpty(i, e)) {
        if (j === k - 1) ok = b[k * W2 + e] ? 1 : 0;
        else if (e < L && cells[e] !== FILLED && b[next + e + 1]) ok = 1;
      }
      b[base + i] = ok;
    }
  }

  // A cell can be empty iff some split of the blocks leaves it outside all
  // of them; it can be filled iff some block covers it in a valid split.
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (cells[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (f[j * W1 + c] && b[j * W2 + c + 1]) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  for (let i = 0; i <= L; i++) fillMark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const prev = j * W1;
    const next = (j + 1) * W2;
    for (let s = 0; s + len <= L; s++) {
      if (hasEmpty(s, s + len)) continue;
      const left = j === 0 ? f[s] === 1 : s >= 1 && cells[s - 1] !== FILLED && f[prev + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? b[k * W2 + e] === 1 : e < L && cells[e] !== FILLED && b[next + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const canFill = run > 0;
    const canBeEmpty = canEmpty[c] === 1;
    if (!canFill && !canBeEmpty) return false;
    out[c] = canFill && canBeEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

/**
 * Line solving to a fixed point. `grid` is changed in place.
 * Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
 * `seedRows`/`seedCols` (optional Uint8Arrays) limit the first pass to the
 * dirty lines; afterwards the queue drives itself.
 */
function propagate(puzzle, grid, seedRows, seedCols) {
  const { width: W, height: H, rows, cols } = puzzle;
  if (scratch.rowBuf.length < W) {
    scratch.rowBuf = new Int8Array(W);
    scratch.rowOut = new Int8Array(W);
  }
  if (scratch.colBuf.length < H) {
    scratch.colBuf = new Int8Array(H);
    scratch.colOut = new Int8Array(H);
  }
  // The scratch buffers are reused across puzzles and may be longer than
  // this puzzle's lines; solveLine trusts cells.length, so pass exact views.
  const rowBuf = scratch.rowBuf.subarray(0, W);
  const rowOut = scratch.rowOut.subarray(0, W);
  const colBuf = scratch.colBuf.subarray(0, H);
  const colOut = scratch.colOut.subarray(0, H);
  const rowDirty = seedRows ?? new Uint8Array(H).fill(1);
  const colDirty = seedCols ?? new Uint8Array(W).fill(1);
  propChanged = 0;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > workLimit) return 'budget';
      if (!solveLine(rowBuf, rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          propChanged++;
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > workLimit) return 'budget';
      if (!solveLine(colBuf, cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          propChanged++;
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  // A grid with no unknown cell left is solved only if every line still
  // fits its clue: a full line is skipped by the passes above, so a cell a
  // column forced can leave a row (or the reverse) full but wrong, and
  // only an explicit check catches it. Without this, the search returns
  // full grids that break clues as if they were solutions.
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verifyGrid(puzzle, grid) ? 'solved' : 'contradiction';
}

/** Whether a full grid satisfies every row's and every column's clue. */
function verifyGrid(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  const col = new Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

/** Line solving with one cell set, on a copy: the copy, its status and how many cells its propagation changed. */
function trial(puzzle, grid, cell, value) {
  const { width: W, height: H } = puzzle;
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const status = propagate(puzzle, g, dr, dc);
  return { grid: g, status, changed: propChanged };
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

/**
 * Probing on `grid` (changed in place): line solving, then each unknown
 * cell tried filled and empty; a value that contradicts is ruled out (the
 * other is set, with everything its trial derived), the cells both trials
 * agree on are set, and it goes on until a full pass moves nothing.
 * Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
 */
function probe(puzzle, grid) {
  const status = propagate(puzzle, grid);
  if (status !== 'stuck') return status;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (work > workLimit) return 'budget';
      const a = trial(puzzle, grid, cell, FILLED);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(puzzle, grid, cell, EMPTY);
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        // The trials can only agree on a cell one of them set: if neither
        // trial's propagation changed any cell, they agree nowhere (they
        // differ at the trial cell itself) and the full scan is skipped.
        if (a.changed > 0 || b.changed > 0) {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
        }
        if (changed) {
          const r = propagate(puzzle, grid);
          if (r !== 'stuck') return r;
        }
      }
      if (changed) moved = true;
      if (work > workLimit) return 'budget';
    }
  }
  return 'stuck';
}

/**
 * Enumerate the placements of one line's blocks that are consistent with
 * the cells already known. A placement is a list of block start positions.
 * Stops after `cap` placements and reports whether more exist.
 */
function linePlacements(cells, clue, cap) {
  const L = cells.length;
  const k = clue.length;
  const placements = [];
  let overflow = false;
  const starts = new Array(k);
  const emptyBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) emptyBefore[i + 1] = emptyBefore[i] + (cells[i] === EMPTY ? 1 : 0);
  const hasEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] > 0;
  const rec = (j, pos) => {
    if (overflow) return;
    if (j === k) {
      // No known FILLED cell may be left uncovered after the last block:
      // from the separator cell right after it (pos - 1) to the line's end.
      const start = k === 0 ? 0 : pos - 1;
      for (let i = start; i < L; i++) if (cells[i] === FILLED) return;
      placements.push(starts.slice());
      if (placements.length >= cap) overflow = true;
      return;
    }
    const len = clue[j];
    let minTail = 0;
    for (let t = j; t < k; t++) minTail += clue[t] + (t > j ? 1 : 0);
    for (let s = pos; s + minTail <= L; s++) {
      if (hasEmpty(s, s + len)) continue;
      if (s > pos && cells[s - 1] === FILLED) break;
      let gapFilled = false;
      for (let i = pos; i < s; i++) if (cells[i] === FILLED) {
        gapFilled = true;
        break;
      }
      if (gapFilled) break;
      starts[j] = s;
      rec(j + 1, s + len + 1);
      if (overflow) return;
    }
  };
  rec(0, 0);
  return { placements, overflow };
}

/** Apply a placement to a line's cells in `grid` (row y or column x). */
function applyPlacement(grid, W, isRow, index, starts, clue) {
  const L = isRow ? W : grid.length / W;
  const filled = new Uint8Array(L);
  for (let j = 0; j < clue.length; j++) {
    for (let t = 0; t < clue[j]; t++) filled[starts[j] + t] = 1;
  }
  for (let i = 0; i < L; i++) {
    grid[isRow ? index * W + i : i * W + index] = filled[i] ? FILLED : EMPTY;
  }
}

/** Number of unknown cells in a row or column. */
function unknownInLine(grid, W, isRow, index) {
  const H = grid.length / W;
  let n = 0;
  if (isRow) {
    for (let x = 0; x < W; x++) if (grid[index * W + x] === UNKNOWN) n++;
  } else {
    for (let y = 0; y < H; y++) if (grid[y * W + index] === UNKNOWN) n++;
  }
  return n;
}

/**
 * Depth-first search. `grid` is the settled state of this node (owned by
 * the caller; never mutated here). `preProbed` means this node's grid was
 * already probed by the caller, so it only needs propagation. Probing runs
 * at depth 0 and 1, where it still collapses whole regions; deeper nodes
 * propagate only, so a probing-dead puzzle cannot burn its budget on
 * repeated full probe passes. `allowProbe` is false for a large
 * propagation-dead puzzle, where a full probe costs far more than it
 * settles: those nodes propagate only, so the work goes to searching.
 * Returns a solved grid, or null when this subtree is exhausted or the
 * work budget ran out.
 */
function search(puzzle, grid, depth, preProbed, allowProbe = true) {
  const { width: W, height: H, rows, cols } = puzzle;
  const g = grid.slice();
  const status = !allowProbe || preProbed || depth > 1 ? propagate(puzzle, g) : probe(puzzle, g);
  if (status === 'solved') return g;
  if (status !== 'stuck') return null;

  // Pick the most constrained line: fewest consistent placements.
  const PLACEMENT_CAP = 256;
  let best = null; // {isRow, index, placements}
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  for (let y = 0; y < H; y++) {
    if (unknownInLine(g, W, true, y) === 0) continue;
    for (let x = 0; x < W; x++) rowBuf[x] = g[y * W + x];
    const { placements, overflow } = linePlacements(rowBuf, rows[y], PLACEMENT_CAP);
    if (!overflow && (!best || placements.length < best.placements.length)) {
      best = { isRow: true, index: y, placements };
    }
    if (work > workLimit) return null;
  }
  for (let x = 0; x < W; x++) {
    if (unknownInLine(g, W, false, x) === 0) continue;
    for (let y = 0; y < H; y++) colBuf[y] = g[y * W + x];
    const { placements, overflow } = linePlacements(colBuf, cols[x], PLACEMENT_CAP);
    if (!overflow && (!best || placements.length < best.placements.length)) {
      best = { isRow: false, index: x, placements };
    }
    if (work > workLimit) return null;
  }

  if (best) {
    // Branch over the whole line's placements, most constrained first.
    for (const starts of best.placements) {
      const child = g.slice();
      applyPlacement(child, W, best.isRow, best.index, starts, best.isRow ? rows[best.index] : cols[best.index]);
      const solved = search(puzzle, child, depth + 1, false, allowProbe);
      if (solved) return solved;
      if (work > workLimit) return null;
    }
    return null;
  }

  // Fallback: every line has many placements; branch on one cell of the
  // line with the fewest unknowns, filled first (puzzles are ~50% dense).
  let bi = -1;
  let biRow = true;
  let bn = Infinity;
  for (let y = 0; y < H; y++) {
    const n = unknownInLine(g, W, true, y);
    if (n > 0 && n < bn) {
      bn = n;
      bi = y;
      biRow = true;
    }
  }
  for (let x = 0; x < W; x++) {
    const n = unknownInLine(g, W, false, x);
    if (n > 0 && n < bn) {
      bn = n;
      bi = x;
      biRow = false;
    }
  }
  let cell = -1;
  if (biRow) {
    for (let x = 0; x < W; x++) if (g[bi * W + x] === UNKNOWN) {
      cell = bi * W + x;
      break;
    }
  } else {
    for (let y = 0; y < H; y++) if (g[y * W + bi] === UNKNOWN) {
      cell = y * W + bi;
      break;
    }
  }
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    const child = g.slice();
    child[cell] = v;
    const solved = search(puzzle, child, depth + 1, false, allowProbe);
    if (solved) return solved;
    if (work > workLimit) return null;
  }
  return null;
}

/**
 * Sample probing: try a spread of unknown cells (about 400 of them, evenly
 * spaced) both ways. Answers 'solved' (grid set to the solution),
 * 'deduced' (some trial ruled a value out or both trials agreed on a
 * cell, so a full probe is worth running) or 'none' (no trial moved
 * anything: the puzzle is propagation-dead).
 */
function sampleProbe(puzzle, grid) {
  const unknowns = [];
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknowns.push(i);
  const stride = Math.max(1, Math.floor(unknowns.length / 400));
  for (let k = 0; k < unknowns.length; k += stride) {
    const cell = unknowns[k];
    const a = trial(puzzle, grid, cell, FILLED);
    if (a.status === 'solved') {
      grid.set(a.grid);
      return 'solved';
    }
    const b = trial(puzzle, grid, cell, EMPTY);
    if (b.status === 'solved') {
      grid.set(b.grid);
      return 'solved';
    }
    if (a.status === 'contradiction' || b.status === 'contradiction') return 'deduced';
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) return 'deduced';
    }
    if (work > workLimit) return 'none';
  }
  return 'none';
}

/**
 * Solve one puzzle; always returns a grid (unsolved cells as EMPTY).
 * The per-instance budget is set from the puzzle's size. The four large
 * (60-70) puzzles share the run's budget fairly: each gets up to 140k
 * line solves, so the first hard instance cannot starve the later ones
 * (the small and mid puzzles settle for far less). For a large puzzle
 * that propagation leaves almost untouched, the full probe is skipped:
 * it costs ~115k line solves and settles only a few dozen cells, and
 * probing inside the search is off too, so the whole budget goes to
 * searching instead of to probes that move nothing.
 */
function solvePuzzle(puzzle, index, total) {
  const cells = puzzle.width * puzzle.height;
  const maxSide = Math.max(puzzle.width, puzzle.height);
  // This instance's budget: its size cap, but never more than the run's
  // remaining budget minus a reserve for the instances still to come, so
  // an early hard puzzle cannot starve the later ones.
  const reserve = 25000 * (total - 1 - index);
  const cap = maxSide <= 30 ? 60000 : maxSide <= 50 ? 200000 : 140000;
  workLimit = Math.min(TOTAL_WORK_BUDGET - reserve, work + cap);
  const grid = new Int8Array(cells);
  const g = grid.slice();
  if (maxSide > 50) {
    const st = propagate(puzzle, g);
    if (st === 'solved') return g;
    if (st === 'budget') return g;
    if (countUnknown(g) > 0.9 * cells) {
      // Propagation-dead: a cheap sample first (it can still solve), then
      // straight to search with the full budget and no probing.
      const sample = sampleProbe(puzzle, g);
      if (sample === 'solved') return g;
      const solved = search(puzzle, g, 0, true, false);
      return solved ?? g;
    }
    // Not propagation-dead: the full probe may still help; fall through.
  }
  const rootStatus = probe(puzzle, g);
  if (rootStatus === 'solved') return g;
  if (rootStatus === 'budget') return g;
  const solved = search(puzzle, g, 0, true);
  if (solved) return solved;
  // Best effort: the probed grid with unknowns written empty.
  return g;
}

function gridText(puzzle, grid) {
  const lines = [];
  for (let y = 0; y < puzzle.height; y++) {
    let s = '';
    for (let x = 0; x < puzzle.width; x++) s += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
for (let n = 0; n < ids.length; n++) {
  const id = ids[n];
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle, n, ids.length);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
