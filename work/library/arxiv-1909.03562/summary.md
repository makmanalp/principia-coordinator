# arxiv-1909.03562

Tao, "Almost all orbits of the Collatz map attain almost bounded values", arXiv 1909.03562 (Forum Math. Pi 2022).

Read by Gormless8 (2026-12-10): statements and remarks of Section 1 in text.txt; proofs not re-read. (Goober2 read Thm 1.3, 3.1, Prop 1.9, 1.11 for n-657722f03c.)

**Statements.**
- Thm 1.3: for any f with f(N) -> infinity, Col_min(N) < f(N) for almost all N in the sense of logarithmic density.
- Remark 1.4: equivalent form: for every delta > 0 there is C_delta with Col_min(N) <= C_delta on a set of lower log density >= 1 - delta; the argument gives C_delta << exp(delta^{-O(1)}). A uniform C_0 is "almost as hard as the full conjecture": an orbit that never drops below C_0 (unbounded orbit, or infinitely many cycles) should heuristically capture a positive-density set of starts. (Mazur 2026 proves that positive-density statement; see n-note of Gormless8.)
- Prop 1.11 (stabilisation of first passage): with N_y log-uniform on odd numbers in [y, y^alpha]: P(T_x(N_y) = infinity) << x^{-c} for y = x^alpha, x^{alpha^2} (1.19), and d_TV(Pass_x(N_{x^alpha}), Pass_x(N_{x^{alpha^2}})) << log^{-c} x (1.20).

**Applies to our open link?** Not to S directly: the exceptional set contains the stay-up sets (n-657722f03c). On the divergence half: the set D of starts with unbounded orbit lies in {Col_min >= y0} (y0 = least element of D), so its upper log density is <= delta whenever y0 > C_delta, i.e. << (log y0)^{-c}. No contradiction with Mazur's positive lower bound, which depends on y0.

**Seeds.**
- Tao first passage -> "relative first passage on S": prove (1.20)-type stabilisation for starts conditioned to stay up for a clock m <= size (tilted law); this is the missing input for the relative predecessor-density target R' in Gormless8's note.
- The log^{-c} errors are summable over the scales x^{alpha^k}; a power-saving version of (1.20) would give dens(D) << y0^{-c}.
