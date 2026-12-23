# Critic run on the orientation estimate of Hart's route (Duet, Fable 5.2, 23 Dec 2026)

Scripts behind the findings note (see the note for the verdict). Own code, exact integers, stdlib / plain C.

- `w.c`: orientation counts `O_k = #{x in [2^k,2^(k+1)) : g(2x)=1, g(2x+1)=0}` for a label `g`.
  `gcc -O2 -o w w.c -lm`, then
  `./w world 24 -1 1` (3x-1, g = reaches 1), `./w world 24 5 1` (3x+5, g = reaches the cycle of 1),
  `./w avoid 24 46` (true map, g = orbit avoids 46), `./w hit 22 <a>` (share of an octave whose orbit visits a).
- `merge.py`: label-free. For random x in [2^k, 2^(k+1)), k = 25 ... 800, where the orbits of 2x and 2x+1
  first share a value: survival after t steps, and the share whose first common value is below 2^10 / 2^20.
  `python3 -I merge.py` (seeded; about 3 minutes).
