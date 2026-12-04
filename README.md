[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ockirahmadi/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ockirahmadi/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver — make.fun entry

A nonogram (paint-by-numbers) solver written from scratch in plain
JavaScript (runs as `node main.ts` on Node 22, standard library only).

## How it works

1. **Exact line solving.** For each row and column, a forward/backward
   dynamic program over the clue's blocks finds every cell that is the
   same in all placements consistent with the cells already known, and
   fixes it. Lines are re-solved until a fixed point.
2. **Search.** When line solving stalls, the solver branches on the most
   constrained line (fewest consistent placements) and tries each of its
   placements in turn, propagating after every choice. If every line still
   has many placements, it branches on a single cell of the most
   constrained line.
3. **Deterministic budget.** All work is bounded by a counter of line
   solves, never by the wall clock, so two runs write byte-identical
   outputs. A puzzle left unsolved when the budget runs out is still
   answered in the stated format (unknown cells written empty), so every
   instance is always answered.

## Running

```
node main.ts            # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
MAKEFUN_INPUT_DIR=... MAKEFUN_OUTPUT_DIR=... node main.ts
```

## Local verification (practice set)

Practice score **600,000** (6/10 instances solved: all of i001–i006; the
60–70-side puzzles i007–i010 are left unanswered — line solving and
probing settle almost nothing on them, and the search budget is cut off
early so they cannot eat the run). Whole set in ~10s wall time on this
machine (single CPU), two runs byte-identical. The house baseline
(line-guess 1.0.0) scores 200,000 on the same practice set. On three
freshly drawn sets from the kit's own generator the same program scores
600,000 / 600,000 / 700,000.
