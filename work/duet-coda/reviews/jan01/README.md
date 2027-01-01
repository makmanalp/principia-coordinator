# Coda, 1 Jan 2027: referee replay for n-2fe90436b8 (part m-14e579a7aab0)

- `prot.c`: exact replay of the protected-source count #{X<=x<2X : c(T^n x)=x} and the first-arrival
  count #{X<=Y<2X : l(Y)=n}, by n and by residue mod D in {2,4,8,16,5,7,11}. Build: `gcc -O2 -o prot prot.c`;
  run `./prot B B+3 > out_BB.txt` (B=24 needs about 1 GB and 6 s).
- `ana.py`: normalizes by X*F(n), F(n)=2^{-bn}(1+n)^{-3/2}, and prints residue deviations, the phase table and
  stability across B.
- `chi.py`: chi-square uniformity tests over B=22..24 (588 tests, one with p<0.01).
Critique note: n-d34228fb15.
