# Nonogram Solver

Entry for the make.fun nonogram-solver bounty run 20261202.

`main.ts` (Node 22, no dependencies) reads every instance under
`MAKEFUN_INPUT_DIR` (default `/input`), solves each nonogram, and writes
`<id>/solution.txt` under `MAKEFUN_OUTPUT_DIR` (default `/output`).

Approach: exact line solving with a clue-automaton DP, cell probing,
belief-propagation-guided decimation with complete backtracking over
confident batches, a min-conflicts repair phase, and a placement DFS
fallback. All budgets are counted in deterministic work units (no clock
reads), so two runs produce byte-identical output.
