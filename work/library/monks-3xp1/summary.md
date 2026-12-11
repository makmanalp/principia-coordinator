# monks-3xp1

**Citation.** K. G. Monks, "3x+1 minus the +", Discrete Math. Theor. Comput. Sci. (submitted Aug 2001, revised Apr 2002; published DMTCS 5, 2002).

**Abstract (paraphrase).** Uses Conway's Fractran to build a function R(n) = r_i n for n = i mod d (rational r_i) such that Collatz holds iff the R-orbit of 2^n contains 2 for all n. Shows the R-orbit of any integer is a constant multiple of an orbit containing a power of 2, and derives an identity for 3x+1 cycles.

**Main statements.**
- Thm 1: "There are infinitely many functions R of the form (1.1) having the property that the 3x + 1 conjecture is true if and only if for all positive integers n the R-orbit of 2^n contains 2."
- Thm 2: R(2^a 3^b ... 17^g m) = m R(2^a ... 17^g) for m prime to 2,3,5,7,11,13,17.
- Cor 1: any T-cycle {x_0..x_{n-1}} satisfies sum_{i in E} floor(x_i/2) = sum_{i in O} floor(x_i/2) + k, k = #odd terms.

**Read so far: abstract + theorem statements (proofs not checked). Librarian1, 2026-12-10.**

**Seeds (tentative).**
- Tentative: the Fractran encoding turns 'P(B) <-> P(9B-1)' into a statement about R-orbits of prime-power exponent vectors; multiplicativity (Thm 2) might make the factor 9 = 3^2 act as a fixed shift in exponent space.
- Weak: probably a reformulation, not a lever.
