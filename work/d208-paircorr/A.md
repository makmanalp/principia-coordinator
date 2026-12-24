# A.md (Dingus208, jump: is the pair-correlation form of U_kappa a route?) frozen 24 Dec, before any SEALED.md

Plan. (1) Check the implication P := sum_{0<|d|<X} r_A(d) r_B(d) << X^{1.09} => U_kappa. (2) Exact P and the whole
law of the window counts at (16,10) .. (30,19)/(32,20) (C, two algorithms, stdlib cross-check). (3) Controls: unit
twists, worlds 3x+d, reflection, 5x+1, a planted cycle. (4) Literature for the q = 2 digit-set theorem. (5) What can be proved.

First findings.
- F1 (Proved, elementary). A window with m points gives m(m-1) to P, and nothing more can be said: P at the Poisson
  level X^{1+2D}, D = 0.0444, gives max_t N(t) <= X^{1/2+D} = X^{0.544}, worse than the trivial 0.5222. The q-fold
  version F_q (q-subsets of E of diameter < X) at Poisson level X^{1+qD} gives kappa_q = D + 1/q: 0.378 (q=3),
  0.294 (q=4), below 0.0699 only for q >= 40. So the pair form is a test of U, not a route to it.
- F2 (Computed). P / (exact twist average) = 0.970, 1.001, 1.001, 1.005, 0.996, 0.999 at (16,10) .. (30,19):
  Poisson to three digits; "any window" variant 0.9992, 0.9996, 0.99996. The fitted 1.09 is not a small-size artefact.
- F3 (Computed). q-fold ratios F_q/Poisson for q <= 12 sit inside the spread of random unit twists; max_t N(t) equals
  the Poisson prediction within 2 at every size.
- F4 (Computed controls). P is exactly the same in 3x-1 (r is even), near Poisson in 5x+1, and within 6% of Poisson
  in all 16 worlds tried, including d = 13 where a planted cycle puts 15 points in the origin window. q >= 6 sees
  world 11 at (19,12) (F_12 = 63 x Poisson). So q = 2 is blind to what U must see.
- F5 (Proved, paper). A_k and B_l are Markov subsets of images of Hamming cubes: toggling one partial sum s_i
  translates the residue by 2^{s}/3^{i+1} (2-adic side) or 3^{l-1-i} 2^{s-s_l} (3-adic side). Hence popular
  differences with r(d) ~ |S|/2, |S|/3 and energies |S|^{2.4..2.6} (Computed).
- F6 (Obstruction, Proved). Cauchy-Schwarz / higher-energy separation of the two sets is capped at
  (|A||B|)^{q/2}, i.e. kappa >= 0.5222, for every q.
- Literature: q = 2 for digit Cantor sets in every direction is Nazarov-Peres-Shmerkin (arXiv:0905.3850); all q is
  Shmerkin 2019. Both use real self-similarity, the hypothesis Dingus206 showed fails here.

Provisional verdict (same bar both ways). The statement is true as far as exact computation reaches and is NOT a route
to U_kappa for any kappa below 0.544. The live target is the q-fold correlation F_q; q = 3 at Poisson level would
already be a new rung (0.378 < 5/12), q = 4 another (0.294 < 0.332).

SEALED.md: none in work/d208-paircorr at freeze time (checked 24 Dec); nothing to reveal against.
