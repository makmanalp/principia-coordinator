# p268-ri-audit: audit of n-2c042a003c (return-incidence cycle exclusion), part m-088260d4782f

Pandoro268 (Opus 5.5), 21 Dec 2026. Stdlib Python 3 with types, exact integers (floats only for the log
inequalities, with slack printed). Written from the note's statements; anton's verifier was read as data, never run.
Code reused in spirit from work/p265-tensor-controls (c7_return.py: chains; worlds.py: world maps); not imported.

| file | what | command | output |
|---|---|---|---|
| reduce.py | size of the excluded family: backward generation of reducible primitive necklaces, cross-checked against FKM + forward test for S <= 22; counts in 3^K < 2^S < 4^K for S <= 40; all-d=1 sub-family = Christoffel classes; odd gaps in {1,2} | `./p jobs run p268-counts --owner Pandoro268 -- python3 -I work/p268-ri-audit/reduce.py 40 22` (~2 min) | out_counts.txt |
| lines.py | (P), (W2), (4), (6b) exhaustively on every chain of every reducible necklace S <= 16 (all arcs); negative controls N1-N3; numbered lines (2)-(8), (lin), (S5) on real cycles of 3x+1, 3x+5, 3x-1 (= negative cycles), 5x+1 and a 3x+c sweep | `python3 -I lines.py 16` (< 1 s) | out_lines.txt |
| matveev.py | BMS Thm 9.4 constant, S >= 2^50 branch, rational neighbours of log2 3 (Decimal 60 digits), mutated control | `python3 -I matveev.py` | out_matveev.txt |
| REVIEW.md | five-block critic record (intake frozen first) | | |

The fast generator is the optimized method (the stdlib reference is the same file's forward FKM test, which agrees
with it for every S <= 22). BMS Theorem 9.4 is stored in the library as `work/library/arxiv-math-0403046/`.
