# dingus127-tower21: Step on (2;1,4) deep towers via the cashed same-cofactor sibling (delta >= 21)

Note n-375b7a9257 (18 Dec 2026, part m-f3191c395625); Lean task lean-21a8434a7dd5. `note.md` is the draft (the posted
note differs in two words). Python stdlib, each under a minute:

- `verify.py WORD 21 400 3`: class identity, both cash inequalities, S-membership (ray 0) on 960 parents, h = 81..400.
  WORD = 01001111111010111111010110101110101011011000000100
- `shortest.py 21 200000 140 0.75 7`: biased search for short absorbed words (letters of the original y).
- `mc21.py 21 3000 12800 11`: Monte Carlo shares (log in `mc21_3000.log`).
- `census.py 81 400 5 3000`: actual long-ascent parents merging with siblings 21..24.
- `extras.py`: affine data of the class identity; literal 3x+d transfer check (CONTROLS row 1).
- `dbg.py`: scratch (shows the role swap at d = 0 that word extraction must translate).
