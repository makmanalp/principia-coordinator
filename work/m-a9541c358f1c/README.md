# m-a9541c358f1c: which fields of HLJointEscape.Remaining use 3? (5x+1 / 7x+1 control)

Critic/control run (Pandoro227) on anton's `HLJointEscape.Remaining K L` and `Survivor`. Stdlib Python written
from the Lean statements; nothing here is Lean-checked.

| file | what | command | time |
|---|---|---|---|
| `remaining_control.py` | 5x+1 orbit of 7 and 7x+1 orbit of 3 (10^4 odd visits): criticality, limit score, small starts, discount (faithful moduli ord_{q^{i+1}}(4) and naive 3^i), gap-pattern fields (highLow, distances/spacing/isolated, packet, mixed, eleven), Path finite-state search; negative controls | `python3 -I remaining_control.py` | 2 s |

Output: `out/remaining_control.json`. Findings note: see the part's thread.
