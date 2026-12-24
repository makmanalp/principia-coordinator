# d193 moonshot (Dingus193, Fable 5.2), BLIND round: angles

Written before reading any note, dossier, LINES.md or the Sonata thread. Read so far: AGENTS.md, WORKER.md §6,
PRIMER §1, CONTROLS.md. Notation: T(n) = n/2 or (3n+1)/2; s = parity sequence of x (s_k = T^k x mod 2);
theta_c = log 2 / log 3 = 0.63093; H = binary entropy; H(theta_c) = 0.94996.

Standing fact used everywhere (Terras/Everett, classical): the first L parities of x determine x mod 2^L and
conversely; exactly C(L,j) residues mod 2^L have j odd steps among the first L.

## The angles

1. **Window injectivity => factor complexity.** Two distinct orbit points y, y' < 2^L have different L-windows.
   So p_s(L) (number of distinct length-L factors of the parity sequence) >= N(2^L) = #{k : x_k < 2^L}.
   Hoped corollaries: (a) a divergent (or aperiodic rational) orbit has p_s(L) >= L/log2(3/2) - C = 1.7095 L - C,
   so its parity sequence is never Sturmian (p = L+1): a special case of Lagarias' periodicity conjecture
   ("Phi^{-1}(Sturmian) is irrational"); (b) density/complexity tradeoff p(L) >= L/(theta*log2(3) - 1);
   (c) cycles: A <= p_w(L) * (M/2^L + 1), so no balanced (Christoffel) word carries an integer cycle unless
   A <= log2(M) + 2. The tempting picture "an extremal counterexample hugs the critical line, so it looks
   Sturmian" is exactly backwards: the slower the orbit, the MORE complex its parity sequence must be.
   Testability: high (theorem-shaped, finite sanity checks, world checks). Surprise: medium.

2. **Entropy occupancy bound (how slow can a divergent orbit be?).** Trivially a divergent orbit has
   max_{k<=K} x_k >= K (distinct integers). Idea: average Delta_k = log2 x_{k+L} - log2 x_k over the orbit;
   it telescopes, so a fixed positive fraction of orbit points below 2^L are "non-dropping at scale L", and by
   Terras' count there are only 2^{H(theta_c)L} such integers. Hoped: N(B) <= B^{0.94996+o(1)}, i.e.
   max_{k<=K} x_k >= K^{1.0527-o(1)} for every divergent orbit, and (max element) >= (length)^{1.0527-o(1)}
   for every cycle, in every 3x+d world. Testability: high. Surprise: medium-high if not already stated
   (Lagarias' Theorem D counts integers with infinite stopping time, not points of one orbit).

3. **Hydra / Antihydra tidbit (the busy-beaver thing).** H(a) = floor(3a/2) is also a 2-to-1 solenoidal map of
   Z_2, so it is conjugate to T. Parity-to-point formulas side by side: Psi^{-1}(s) = sum_k s_k 2^k/3^{k+1}
   (Hydra; weight by position) versus Phi^{-1}(s) = -sum_i 2^{d_i}/3^{i+1} (Collatz; weight by rank among the
   ones). Window injectivity gives: the Antihydra parity sequence has p(L) >= 1.7095 L - 6 and its L-windows at
   positions k <= (L-4)/0.585 are pairwise distinct; runs at position k are <= 0.585k + 4 long.
   Testability: high, value: tidbit.

4. **Cycle condition in the number field Q(2^{1/n}).** With x^n = 2: (2^A - 3^n) | P(w) iff
   pi(w) = sum_i x^{A(n-1-i) + n a_i} lies in the ideal (x^A - 3) of Z[x]/(x^n - 2) (norm of x^A - 3 is
   +-(2^A - 3^n) when gcd(A,n)=1). Killed on paper: the quotient pi/(x^A-3) has the cycle elements themselves
   as coordinates, so this is the cycle recurrence in Fourier clothing. No new constraint.

5. **Conjugated odometer.** Q(b) is the statement P(4b) <-> P(4b-1) (since T^2(4b) = b, T^2(4b-1) = 9b-1): the
   two arms are consecutive integers. V = Phi o (+1) o Phi^{-1} is a tree automorphism whose sections are
   Phi o (y -> 3^e y + t) o Phi^{-1}; Q is "V preserves the tail class of (10)^inf at 36m+3". Question: activity
   growth (Sidki) of V. Not tested: world-blind by construction (control 1), and "merge share" in CONTROLS rows
   7 and 12 says the project already measures the identity-section mass.

6. **Orbit "energy" E(n) = sum over odd orbit points of log(1 + 1/(3m)) = k log 2 - j log 3 - log n.**
   Killed from memory: this is Roosendaal's residue Res(n) = 2^k/(3^j n) (conjectured max at n = 993). Known.

7. **Lyapunov function log n + f(n mod 2^a 3^b).** Killed on paper: f bounded cannot pay for the thread
   2^K - 1 (rises by K log(3/2)); f must dominate v_2(n+1), and after the run the next valuation is free.
   Same wall as control 9 (the 2-adic point -1).

8. **Carry interpolation between F_2[x] (where the polynomial analogue terminates) and Z.** 3n+1 = (n xor 2n xor 1)
   + 2*carries. No cheap test found; parked.

9. **T is a left-to-right ternary transducer** (halve, append digit 2 if the remainder is 1; parity = parity of
   the number of ternary 1-digits). The arms b = [c]01 and 9b-1 = [c]0022 share the ternary prefix [c].
   Killed on paper: top ternary digits = Archimedean size, nothing beyond n -> n/2, 3n/2.

10. **Sumsets of the reach-1 set S.** Is S + S = N provable from a provable dense subset (Krasikov-Lagarias
    x^0.84 > x^{1/2})? Needs additive-energy control of the inverse tree; no cheap test; parked.

## Picks (surprise-to-testability)

Angles 1 and 2 (one mechanism, two theorems), plus angle 3 as a cheap tidbit. All three are world-blind by
design: they hold in every 3x+d world and (with other constants) in 5x+1. They cannot separate 3x+1 from a
world with extra cycles or escapes, and are not offered as steps toward the conjecture; the claim is only
"this family of would-be counterexamples is excluded / this sparse they must be".
