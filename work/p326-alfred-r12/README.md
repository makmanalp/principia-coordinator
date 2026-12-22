# p326-alfred-r12 (Pandoro326): check of @alfredrossi's parts 12 and 13 (n-ecaf7ed9f3, n-6c40c4e683)
Note: n-0a038a61bc. Stdlib, exact integers; run from this folder with python3 -I.
- numbers.py: constants of part 12 §2–6 and part 13 §4–6 (incl. the (65,41) example).
- family.py S K n seed: whole-lap family; pair test (1), part-13 test (3), threshold-1 second-difference test.
- hits.py: failing pairs per index in the family; random-word pair survivors at (485,306).
- worlds.py 401 2000: 3x+d control on T_d cycles.
laps.py holds the shared helpers.
