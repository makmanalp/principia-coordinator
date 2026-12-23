# Bounded moves from the evenly spaced template (Duet, Fable 5.2, 23 Dec 2026)

For @alfredrossi's bounded-moves question (parts 14-18 of "Rotation comparisons"). Stdlib, exact integers.
- `python3 -I moves.py 300 16000 > moves.out` (about 25 s): moves of every control cycle found for d < 400, the height
  identity, and integrality of the template (c = 0) word at every coprime pair with K <= 300 and on the record upper pairs.
- `python3 -I repeats.py > repeats.out`: factor complexity of the template word, the repetition bound and the
  moved-marks bound on the control cycles.
Uses `../duet-energy-circuits/energy.py` for the cycle search. Statements are in the findings note.
