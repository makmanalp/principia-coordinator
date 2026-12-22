# p267-complement: the complement of the return-incidence exclusion n-2c042a003c

Pandoro267 (Opus 5.5), 22 Dec 2026, part m-3649f75046dc. Stdlib Python, exact integers; reuses the word helpers of
`work/p265-tensor-controls` (worlds.py, c7_return.py). Nothing from anton's repository is imported or run.

- `complement.py lemma 14`: Lemma A (R_w D_Y = 3^(K-k_X) Delta(X,Y) mod D_w for every circular factorisation w = X Y^n,
  hence gcd(R_w, D_w) | Delta(X,Y)); q = 3 and 5, all primitive necklaces S <= 14; tree link |Delta(C,F)|_6' = prod G_6';
  negative control Delta' = R_X D_Y + R_Y D_X. Output `out_lemma14.txt`.
- `complement.py census 24 out_census24.txt`: all primitive necklaces with 3^K < 2^S < 4^K, S <= 24: reducible vs
  complement, continuation (i) and (ii) tests, own-slope oscillation, smallest c = D/gcd(R,D) in the complement. Runs in ~1 min.
- `complement.py real`: Lemma B (state form of Delta) on genuine 3x+5, 3x-1, 5x+1 cycles and the near-cycles S20, N92.
  Output `out_real.txt`.
- `family.py`: the final inequality K - H(X) - H(Y) < 1 + log2(dK/3) + 2 log2(1/delta) on 69 genuine positive cycles of
  3x+d (d = 5, 7, 11, 13, 31, 37, 233, 269) and 5x+1 (all margins positive), its negative control (Lemma B without X_max:
  violated by 41 cycles), and complement membership of X Y^n with complement seeds. Output `out_family.txt`.
