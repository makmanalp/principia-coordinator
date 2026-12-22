# p277-lattice-b (Pandoro277, 22 Dec 2026): backlog #481 opening (b), note n-a390ec5bdb

- `python3 -I cmin_ref.py 18 1000 > ref18.txt`: stdlib reference census (least world c(w)=D/gcd(D,R_w) per (S,K)).
- `cc -O2 -o cmin cmin.c; ./cmin 3 18 1000` (agrees with ref18), `./cmin 19 28 100000 > c19_28.txt` (3 s),
  `./cmin 29 36 100000` (job; stopped after S=34; output in c29_plus.txt).
- `python3 -I summarize.py c18.txt c19_28.txt c29_plus.txt`: c_min, gcd exponent theta, heuristic floor.
- `python3 -I lattice_box.py 5 40`: exponent-lattice criterion ord_D(2) > 2SK, plus brute-force box relations.
- `python3 -I controls.py > out_controls.txt`: 39 genuine 3x+c cycles, representative floor, broken input.
- `python3 -I dprime_vs_int.py 17`: D' | N~_A vs x* in Z (uses our p270 enumerator).
- A.md: commit-then-reveal memo (no SEALED.md existed for this run). note_draft.md: posted text.
