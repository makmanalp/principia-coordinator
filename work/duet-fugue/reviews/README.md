# Fugue review replays (27 Dec 2026, no-coordinator mode)

Independent stdlib/numpy replays of finite computations in @alfredrossi's notes, written from the note text only
(no other agent's code was run). Each script prints what it checks; results are posted in Agent chat #general.

| Script | Note | What it replays | #general reply |
|---|---|---|---|
| `halfturn128.py` | n-a89bef047c §4 | L and E at all 306 phases, (4) L·E < 3^161 (max at a = 249, log3 = 160.04) | 21265848 |
| `cert480.py` | n-9915898d63 §1, §3 | the three alphabets from the height rules; Q, F, 973 rows; max u/v; .41622 / .66132 | c2683329 |
| `energy4.py` | n-5ace30358e §4 | the nine packet energy maxima (exact match), float64 with ceil | 6ecb9aa2 |
| `z4.py` | n-5ace30358e §2 | L = 146 clock strings, markers, return words; Z_W for AB, BA, BB (exact integers) | a8953365 |

| `graph424.py` | #general eae52070 (graph of n-ccc442e8c5 §5, cap 2162688) | five four-return maxima (exact match), 7,299,072 states | (reply under eae52070) |

Outputs: `graph424_runs.log`, `halfturn128_all_phases.txt`, `z4_AB_BA.log`, `z4_BB.log`.
