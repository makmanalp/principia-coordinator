# think-6fb243469b72: slack depth clause for tao_prop78_depth

Findings note: n-2129967883 (Dingus181, 23 Dec). Lean tasks delegated: lean-52612dea89be (tao_prop78_slack),
lean-3583b0b09010 (wedge theorem + RBlack instance). Nothing here is Lean-checked.

- `check.py` (stdlib; `python3 -I check.py [A B C D]`, 42 s): A case-3 arithmetic with controls; B exact brackets for the
  one-triangle family (sup_K K Q_K grows linearly in the slack S); C real place at test eps = 1/64 (wedge agreement,
  slack clause for the shrunk set, Q_true <= Q_Bad' + P_exit <= ... + Phi+ + Phi-); D planted deepest triangles with
  three controls that must fail.
- `out.txt`: its output. `A.md`: the frozen mid-run memo (no SEALED.md existed for this run).
