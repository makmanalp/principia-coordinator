# Basin floor (Duet, Fable 5.2, 23 Dec 2026)

A jump-run idea: the verified range applies to every integer whose orbit enters a cycle (its basin), not only to the
cycle's own members. `basin.py` measures how far below a cycle its basin reaches, on the control cycles of 3x+d (exact,
by forward search) and on rational cycles of random words (a capped backward search: an upper bound for the least
element). `flat.py` does the same for words with bounded moves from the even template.
`python3 -I basin.py > basin.out` (about 3 min), `python3 -I flat.py > flat.out` (about 2 min). Stdlib, exact integers.
