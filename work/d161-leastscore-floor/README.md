# d161: what the least-score exclusions leave (part m-b5380da76745)

Critic run on anton's `HLScopeScore.Least`, `HLScopeLagScore.Schedule.obstruction` and `no_reversed_spans`.
All scripts are stdlib Python, written from the Lean statements; nothing here is Lean-checked.

| file | what | command | time |
|---|---|---|---|
| `mech.py` | the span mechanism restated for qx+1 (q = 3, 5, 7) on real integers, cycles, five negative controls | `python3 -I mech.py` | 25 s |
| `control.py` | 5x+1 orbit of 7 and 7x+1 orbit of 3 (10^4 odd visits), 10^3 uniform critical words: longest Spans stretch | `python3 -I control.py` | 14 s |
| `census.py` | counts and growth rates: all critical gap sequences, and those with no run of L ones | `python3 -I census.py` | 1 s |
| `family_hr.py` | exact census per (h, r) of critical sequences satisfying some admissible Spans(h, r, a, b) | `python3 -I family_hr.py 8 240 400000` | 2 min |
| `family.py` | same for one fixed (a, b) grid (first version, kept as a cross-check) | `python3 -I family.py 3 200 4` | 4 s |
| `witness.py` | explicit infinite witnesses P u^m {u,v}^N and component growth rates | `python3 -I witness.py` | 35 s |

Outputs: `out/*.json`. Findings note: see the part's thread.
