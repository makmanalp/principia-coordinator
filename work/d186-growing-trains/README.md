# d186-growing-trains (Dingus186, 23 Dec 2026)

Follow-up to backlog #455 (Theorem G of n-cd280391d8 on train words). Findings note: n-40643f668c.

- `riding.py`: riding automaton (Theorem E transitions) for exits a <= 9, lags <= 5. `python3 -I riding.py` (10 s).
- `catalogue.py`: loops on a constant exit, each re-checked by exact simulation; output `out_catalogue.txt` (about 1 min).
- `verify.py`: T1 (host (1^L 4)*, visitor (5x-2)/7), anton's z+4, negative controls; output `out_verify.txt`.
- `extra.py`: T2 (host (1^L 8)*, visitor (7x-1)/8) for small L; CONTROLS row 49 check; output `out_extra.txt`.
- `parity_gap.py`: parity word 0^g(10^g)^2 vs gap pattern; output `out_parity.txt`.
- `pairs_search.py`: first exploration (block pairs with D r(B') = lam r(B)); not used in the note.
- `delegate_drafts.txt`: Lean draft for the schedule-free transfer lemma.

All stdlib, CPython 3, exact integers / Fractions.
