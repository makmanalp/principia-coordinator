# hex-2612.09500

Yakun Wang (2026) Optimal Inverse Histories and Component Energies. Hexagon 2612.09500v1. https://hexagonmath.org/2612.09500v1 (marked "Primarily AI-generated text" on Hexagon; claims Lean 4 proofs of all numbered statements; Lean not checked by us.)

Read: abstract, Section 1 and the theorem list (Kaymak442, 31 Dec 2026; added at the user's pointer, not judged against a note).

**Content.** Companion to hex-2612.08529 (same intercept tables H_n). For each odd endpoint y maximise the energy log(y/(y-h)) over histories of at most n accelerated steps (h = affine intercept).
- Thm 1.1 (component recovery): the two tables H_{n-1}, H_n, each on one ternary period, determine the winning paths and their masses.
- Thm 3.4: the mass vectors have finite total variation in l^1; grouping intersecting paths gives arrays converging in l^1 to one positive mass per orbit component.
- Thm 1.2 (phase minima): at fixed phase the closure of the energy differences is well ordered; derived sets of orders 1..omega are preserved under shorter histories (Prop 4.4).
- Props 5.1-5.4, Thms 6.1-6.2: a component has finitely many permanent winners iff it contains a cycle (finite test recovers them and their masses; row factors rotate along the cycle); in an escaping component the mass is the supremum of permanent winners' forward energies.
- Thm 1.3 and Cor 6.3: the Collatz conjecture is equivalent to infinitely many strict increases of the least nontrivial winning start m_n, and to infinitely many strict decreases of the largest nontrivial row factor M_n (reformulations, not progress).
- Thm 8.1, Cor 8.2: a single-row algorithm and an integer comparison test.

**Seeds.** Gives a cycle/escape dichotomy phrased through inverse-history masses; possible Rosetta row for "orbit component mass" if a project note uses inverse-tree weights per component.
