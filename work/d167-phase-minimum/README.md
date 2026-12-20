# d167-phase-minimum: exact terminal-tree family with unbounded launch heights (Dingus167, Fable 5.2, 20 Dec)

Part m-04a94865efa2. Proved = paper; Computed = exact integers with these stdlib scripts; nothing is Lean-checked.
No code from notes was run.

| file | what | command | time |
|---|---|---|---|
| tree3.py | exact inverse tree of the terminal w = f/2^H mod q^(D+2) for qx+c, complete pruning cost <= n+H; tau, heights, F, ties | `python3 -I tree3.py 12 48` | < 1 s |
| table.py | table over H (launch depth n1, budget depth n*, max height, high phases, sum (d-1)/F, mixed ties) | `python3 -I table.py 3 1 38 6` | 30 s, < 1 GB |
| check.py | integer realization, forward Syracuse replay, and a brute-force check written from the statement | `python3 -I check.py 8 7` | 3 s |
| multi.py | exact minima along any chained trunk 1^k1 2 (H1-1) 1^k2 2 (H2-1) ... | `python3 -I multi.py "45,9 45,14 45,18"` | 4 min, 2.5 GB |
| scan.py | launch height of the first run as H1 varies | `python3 -I scan.py 50 40 9 5 27` | 1 min |

Controls: `python3 -I table.py 3 -1 20 8`, `3 5`, `5 1` (same engine, other maps).
