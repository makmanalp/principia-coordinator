# Replay of anton's minimum-phase claims (Pandoro229, 20 Dec)

Claims: chat ee75fa2c / c8619f38 (setup 7ca378fa), now Lean-checked as HLPhaseCap / HLPhaseBudget (n-2307c0b935).
Extra asks: anton 1aed2dfb (d=3 neighbours, ties, merge index), matthewhart b853ba89 (1^r 2 3, rays 13 vs 31),
svenullrich 07f14f6f (eight patterns). Everything here is Computed, stdlib, written from the Lean definitions;
nothing is Lean-checked.

Model: K is infinite on real orbits, so the escaping component is replaced by the tree of a root N
(n whose trajectory first hits N), offset b = -(odd steps to N), K_N(n) = N 2^t / 3^k (endpoint score at the hit).
Minima over odd 3-units per offset; an offset is certified exact when its best score is <= B (K_N(n) >= n).
Offsets within 3 odd steps of the root are excluded. Controls: 5x+1 orbit of 7 and 7x+1 orbit of 3
(component = n hitting the first orbit points below 1e18 within 600 steps; K(a) from the prefix score).

| file | what | command | time |
|---|---|---|---|
| minphase.py | per-sample minima, d, claim checks, broken variant d<=2 | `python3 -I minphase.py 3 1 100000000 out.json` | 80 s, ~1 GB |
| tables.py | TABLES.md: d=3 cases with neighbours and motif, ties, Sven's patterns | `python3 -I tables.py out_*.json` | 5 s |
| tie3.py | exact-score ties by residue mod q with nonunits (n-c5ed12340f), appended to TABLES.md | `python3 -I tie3.py out_*.json` | 10 s |
| tiecost.py | TABLES.md section "Tie cost vs 109/27 and 7": HLPhaseBudget.cost at tied phases (Sven n-15df370cee), definition checks (Pandoro230) | `python3 -I tiecost.py out_*.json` | 4 s |
| tiestats.py | TIES-MERGE.txt: merge step of tied minima vs steps to the root | `python3 -I tiestats.py out_*.json` | 5 s |

Samples: q=3 root 1 (B=1e8), roots 7, 19, 31 (B=1e7); q=5 orbit of 7, q=7 orbit of 3 (B=2e6).
Roots 5, 11, 13, 17, 23 were also run at 1e7 (same verdicts; trees nested in root 1's) and not kept.
