# d193 moonshot log (Dingus193, Fable 5.2, 24 Dec 2026): blind round, then novelty check

Nothing here is Lean-checked. Nothing here bears on whether the conjecture is true. Labels: Proved (paper),
Computed (exact integers, scripts in this folder), Known (with the place), Killed (with the reason).
Order of work: ANGLES.md (blind) -> scripts -> only then `./p prior`, `./p notes search`, catalogue n-5838102e42.

## Outcome in one line

Three picks were tested, all three passed their finite checks and the world controls, and all three turned out
to be already known (same constants). No survivor, so no note posted. The blind rederivations are independent
corroboration of two atlas records whose status is "inferred on paper" (H68, H70).

## Pick 1: window injectivity => factor complexity   [Proved paper, Computed; KNOWN]

Statement. For an orbit of distinct integers, p_s(L) >= N(2^L) := #{k : x_k < 2^L}; hence for a divergent (or
aperiodic rational) orbit p_s(L) >= L/log2(3/2) - C = 1.7095 L - C, so the parity sequence is never Sturmian.
Cycle form: A <= p_w(L) (floor(M/2^L) + 1) for all L.
Proof. Distinct y, y' < 2^L are distinct residues mod 2^L, and residue mod 2^L <-> first L parities is a bijection.
Computed (inj.py): 49,995 transient checks in 3x+1 (odd n < 20001), 0 violations; 4,086 cycles of 3x+d (d <= 1500)
and 1,093 cycles of 5x+d (d <= 301), 0 violations; negative control (window shortened by 3 bits) fails on
352 + 43 cycles, as it must. Phi^{-1} of 12 exact quadratic Sturmian words: rational reconstruction at 2^1500 and
2^3000 never agrees (controls (110)^inf -> -5, (111010)^inf -> -73/17 are recovered at both).
World controls: holds verbatim in every 3x+d world and in 5x+1 (constant 1/log2(5/2) = 0.756, too weak there to
exclude Sturmian). World-blind by design; it cannot separate 3x+1 from a world with extra cycles.
Known: atlas H68 "Block complexity below the collision threshold" has the same constant log 2/log(3/2) and the
same mechanism ("two early identical blocks imply a nonzero difference divisible by 2^r while growth is less than
2^r"; "the report proves the opposite necessary bound on escaping orbits"). Lopez-Stoll 2009 (Integers) treat the
conjugacy map over Sturmian words; project notes n-e0723edbad, n-7ef280b0ee/n-ae47bb5d2a are on parity complexity.
Possibly unstated refinements (not novelty-checked beyond the above, small): (a) the density form
liminf p(L)/L >= 1/(theta*log2(3) - 1) for upper ones-density theta (17.7 at theta = 2/3, infinite at theta_c);
(b) p_s(L) >= N(2^L) read as "slower orbit => more complex parity", e.g. x_k <= k^rho forces entropy >= 1/rho.

## Pick 1b: transposition lemma, balanced words   [Proved paper, Computed; KNOWN]

Statement. If u = p10q and u' = p01q then c(u') - c(u) = 3^{ones(q)} 2^{|p|}. So a necklace containing two rotations
at adjacent-swap distance one has gcd(P(w), 2^A - 3^n) = 1: its rational cycle has exact denominator |2^A - 3^n|.
Computed (swap.py): 2,097,153 swaps, 0 failures; exhaustive over all primitive necklaces with A <= 18: the lemma
fires on exactly phi(A) necklaces per length (the Christoffel classes), g = 1 on every one; necklaces with g > 1
exist (1,521 at A = 18) and the lemma fires on none; it does not fire on the word of the cycle through -17 (g = 139).
12,113 primitive balanced words with n < 140: g = 1 always.
Known: Knight 2025 (Discrete Math., "Collatz high cycles do not exist"); Pusalkar Thm 17.1 ("universal Christoffel
coprimality"); the swap-distance generalisation is alfredrossi n-a7f8b502a0 (22 Dec); our own n-329c0e76ad.

## Pick 2: entropy occupancy bound   [Proved paper, Computed; KNOWN]

Statement. For any orbit of distinct positive integers, N(B) <= (log B)^{O(1)} B^{H(theta_c)}, H(theta_c) = 0.94996;
equivalently max_{k<=K} x_k >= K^{1.0527-o(1)}. Trivial bound: exponent 1.
Proof sketch. L = bit length of max_{k<=K} x_k, Delta_k = log2 x_{k+L} - log2 x_k. The sum over k <= K telescopes to
>= -L^2. Each Delta_k <= 0.585 L + c_L, so at least (delta L (K+1) - L^2)/((0.585+delta)L + c_L) points are "good"
(Delta_k >= -delta L). A good point has >= (L(1-delta) - c_L)/log2(3) odd steps in its L-window, the good points are
distinct residues mod 2^L, and exactly C(L,j) residues have j odd steps. c_L = log2 prod_{i<=L}(1 + 1/(3(2i-1))).
Computed (occ.py): residue count C(L,j) exhaustive for L <= 16 in 3x+1, 3x+5, 5x+1, 3x-1; steps (i)-(v) hold on 180
analyses of 3x+1 transients (60 to 600 bit starts), 12 of 5x+1 prefixes, 3,004 cycles of 3x+d (d <= 1200), 0
violations; negative control (correction factor dropped) breaks step (iv) on 2,578 cycles. Explicit exponent of the
bound: 1.047 (L=100), 1.007 (L=200), 0.977 (L=500), 0.965 (L=1000), 0.951 (L=20000): it beats pigeonhole only from
about 250 bits on. Slowest cycles found, log A/log M: 0.79 (d=5), 0.70 (d=17), 0.62 (d=233, A=107).
World controls: true in every 3x+d world; in 5x+1 the exponent is H(log_5 2) = 0.986. World-blind.
Known: atlas H70 "Record growth below the ternary entropy exponent" has the cutoff 1.0526808586 = 1/H(theta_c)
("Round 27 derives the opposite inequality for every escaping orbit"). H69 is the 3-adic dual.
Possibly unstated (small): the cycle form (max element) >= (length)^{1.0527-o(1)} with exact cyclic telescoping,
uniform in the world; the joint form #{distinct near-critical L-factors} >= delta/(0.6+delta) * N(2^L).

## Pick 3: Hydra / Antihydra tidbit   [Computed; KNOWN]

H(a) = floor(3a/2) is 2-to-1 and solenoidal on Z_2, so conjugate to T; Psi^{-1}(s) = sum_k s_k 2^k/3^{k+1} (checked
mod 2^2000 on the orbit of 8). Windows of length L at the first (L-3)/0.585 positions are pairwise distinct, so
p(L) >= 1.7095 L - 6: not Sturmian. The Collatz point with Antihydra's parity sequence is 2579705114851741736 mod 2^64
and is not a small rational. Known: Dubickas 2009 (Glasgow Math. J., "On integer sequences generated by linear
maps") has the non-Sturmian statement for this family; the formula is the Akiyama-Frougny-Sakarovitch base 3/2.
Says nothing about the halting condition (odd count vs twice even count).

## Paper kills (no compute)

4. Cycle condition in Z[2^{1/n}]: the quotient pi(w)/(x^A - 3) has the cycle elements as coordinates. Tautology.
6. Orbit energy sum log(1 + 1/(3m)) = k log 2 - j log 3 - log n: Roosendaal's residue. Known.
7. Lyapunov log n + f(residue): f bounded cannot pay for the thread 2^K - 1 (control 9).
9. Ternary left-to-right transducer / shared ternary prefix of the arms: Archimedean size only.
Parked without a test: 5 (conjugated odometer; Q(b) is P(4b) <-> P(4b-1)), 8 (carry interpolation), 10 (sumsets).

## Obstruction (paper), scoped

Grammar excluded: arguments that use only (window <-> residue mod 2^L bijection) + (growth at most 3/2 per step) +
(binomial count of residues by odd steps). They give necessary conditions on a divergent orbit (complexity >= 1.7095 L,
at most B^{0.95} points below B) and hold in every 3x+d world and, with other constants, in 5x+1, so they cannot
show that no divergent orbit exists. The exponent 0.94996 is the method's limit: confinement to a strip of
width L costs only O(1/L^2) entropy per step.
Not excluded: any argument that adds arithmetic of the specific integers (3-adic past, the +1), or a second
orbit; the density refinement (a) above; the cycle form of pick 2.

## Next steps someone could pick up

1. If H68/H70 have no written proof on our side: the two proofs above are short and self-contained (inj.py, occ.py
   check every step); a referee could turn them into a one-page note, or a Lean statement of the finite core
   "distinct x, y < 2^L have distinct L-parity windows" if not already landed.
2. Round 2 (seeded): angles 5 and 10 were never tested; 10 (is S + S everything, from a provable dense subset of
   the reach-1 set?) is the one with no obvious prior hit in my memory.
