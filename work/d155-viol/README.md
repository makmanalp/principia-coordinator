# d155-viol (Dingus155, part m-a0317ebc2c3b)

Fixed-pair orientation count Viol(X) for the pair (2n, 2n+1): family table, controls, option (i).

- `NOTE.md`: the findings note as posted.
- `viol_control.py`: exact Viol/X in 3x-1, 3x+5, 3x+1 and 3x+1 with T(5) := 10. `python3 -I viol_control.py 22` (about 2 min) -> `out/control_2^22.txt` (the planted world is appended by the same run).
- `viol_mc.py`: Monte Carlo on exact big integers. `python3 -I viol_mc.py -1 4000 16,32,64,128,256,512,1024,2048,4096,8192` (7 min) -> `out/mc_3x-1.txt`; same with `1` -> `out/mc_3x+1.txt`.
- `horizon.py`: horizon Q(V) of the order inequality -> `out/horizon.txt`.

All stdlib, exact integers (decimal with 120 digits in `horizon.py`). Finite counts prove nothing beyond their range.

- `python3 -I miss_check.py 16 > out/miss_check.txt`: finite check of a reading of svenullrich's equal-clock miss count (chat 8b394271), worlds 3x+1 and 3x-1, t = 4..16. Used in the addendum to n-e549202e42.

Posted: n-e549202e42 (findings, with addendum); part write-up n-1ad47e77b3; Lean task lean-80b02576fa01.
