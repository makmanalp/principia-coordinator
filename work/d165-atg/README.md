# d165-atg: ATG bridge moonshot (Dingus165, 20 Dec 2026)

Memo: `A.md` (round 1 blind, round 2 comparison). Nothing here is Lean-checked. Scripts are stdlib, `python3 -I`.

| script | what it checks | command (runtime) |
|---|---|---|
| `hankel_budget.py` | three-place budget of `det Hankel_r(b)`, `b_l = n_l/q^(m_l)`, along one orbit | `python3 -I hankel_budget.py 27 14` ; `... 187 16 3 5` ; `... 7 14 5 1` (seconds) |
| `v2_stats.py` | distribution of `v_2(det)` vs a random Hankel matrix over `Z/2^64` | `python3 -I v2_stats.py 8 3000` (about 10 s) |
| `long_cycles.py` | long primitive cycles of `3x+d` with small `d` (height/log2 k records) | `python3 -I long_cycles.py 4000 1200` (about 1 min) |
| `cocycle_module.py` | `F_p`-corank of the twisted first-return matrix = number of cycles with `p | 2^k-3^m` | `python3 -I cocycle_module.py 1 -400 400` ; `... 5 1 400` (seconds) |
| `twisted_hankel.py` | Hankel window rank of a twisted label over `F_p` in world `d` | `python3 -I twisted_hankel.py 5 5 2048 19` ; `... 7 7 2048 5` (seconds) |

No data files. The ATG TeX source was read from a scratch copy (not stored here).
