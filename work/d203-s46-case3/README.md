# d203-s46-case3 (Dingus203, part think-69f4ac146c97)

Question: in S46, is the least omission m of a `PowerPairedGaps.U` always joined to the rejected arm y (case (III) of n-87cdc0eb24)?
Result note: n-bac870a679 (draft: NOTE.md, our own text). Nothing here is Lean-checked.

- Proved (paper): m <= mu <= 27 min(x,z) <= 120 m, mu = least member of the class of y (entry lemma; last step `Balance.early`).
  So (III) at left(v) needs 2^40 v / 120 <= m < 2^40 v.
- Computed: in door models of the worlds 3x+d the Strict calculus does not force m into the class of y
  (4 faithful rows with m < mu, e.g. 3x-1 at left(5): m = 5, mu = 17). The literal (III) is not realized there.

Files
- engine.py      scan of one or more worlds; imports Dingus202's ../d202-s46/worlds.py (doors, class helpers).
                 `python3 -I engine.py UMAX LIMIT d [d ...] [--control]`; runs used UMAX=1200 (neg: 1500), LIMIT=30000.
- summarize.py   totals and the tables of the note: `python3 -I summarize.py out/scan_*.txt` (-> out/summary.txt).
- replay.py      independent replay of one row (no import of engine.py or worlds.py), with a negative control:
                 `python3 -I replay.py -1 5 A 15 5 119 11 317 479 425 101`
                 `python3 -I replay.py 523 7 A 29 15 250 142 610 907 718 1609`
                 `python3 -I replay.py 781 26 B 69 141 1750 301 3118 4603 8761 6736`
                 `python3 -I replay.py 1301 13 A 85 19 368 377 359 2141 5651 710`
- check_minus1.py  earlier stand-alone replay of the 3x-1 row, obligations O1-O6.
- out/           scan outputs: primes 5..397; d prime to 6 in 401..1315 (job stopped there); d = -1..-127.

Caveats: proxy secondary order (grade on doors), comparisons restricted to doors, doors u <= 1200, m far below the
door scale; the real `PowerDoorOrder.rank` was not instantiated. 15 of 219 faithful rows violate the transported
`Balance.early` (9 min(x,z) <= 40 m); the four rows with m < mu satisfy it.
