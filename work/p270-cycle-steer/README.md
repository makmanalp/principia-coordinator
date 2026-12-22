# p270-cycle-steer (Pandoro270, 22 Dec 2026)

Part prove-cycle-long-words, under anton's steer msg 75887420 (universal cycle exclusion).
Stdlib Python, each runs in well under a second:

- `python3 -I stuck_identity.py 15` -> out_identity.txt: the stuck-level identity
  Delta(A,B)*N_A = D*q on every two-block coding reachable by binary return steps, all primitive
  necklaces S <= 15, plus a mutated-N_A negative control.
- `python3 -I stuck_tests.py` -> out_tests.txt: stuck-level data for 0101010110111, 000100111111 and
  the genuine 3x+5 cycles with minima 187, 347.
- `python3 -I world_control.py` -> out_worlds.txt: world form D | c*Delta*N~_A on 39 positive cycles of
  3x+c (c = 5, 7, 11, 13, 37, 233) and the broken form without c.
