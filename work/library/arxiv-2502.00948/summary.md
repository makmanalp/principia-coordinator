# arxiv-2502.00948

**Citation.** O. Rozier and C. Terracol, "Paradoxical behavior in Collatz sequences", arXiv:2502.00948v5 [math.GM] (2025, rev. May 2026).

**Abstract (paraphrase).** For T(n) = (3n+1)/2 or n/2, a finite sequence Omega_j(n) is 'paradoxical' if its coefficient 3^q/2^j < 1 but T^j(n) >= n. The authors show that infinitely many paradoxical sequences would follow from a non-convergent orbit, so finitely many paradoxical sequences imply Collatz. They enumerate them (593 with n <= 4614) and give necessary conditions supporting Terras' coefficient-stopping-time conjecture.

**Main statements.**
- Thm 1.3: "There are exactly 593 paradoxical sequences that begin with an integer lower than or equal to 4614. If there are any more of them, they must start above 2.8 x 10^19. Conversely, if there exist no others, then the Collatz conjecture is true."
- Thm 2.4: bounds (3^q - 2^q)/2^j <= E_j(n) <= ... on the remainder term.
- Thm 3.2: an n >= 2 with infinite stopping time yields infinitely many paradoxical sequences starting at 2^k n. Cor 3.3: finitely many paradoxical sequences => Collatz.
- Thm 4.2, Cor 4.3-4.4: necessary conditions via the harmonic mean of odd terms.
- Cor 5.4: t(n) = tau(n) (stopping time = coefficient stopping time) for 2 <= n <= 2.8e19.

- Def 1.1: Omega_j(n), n > 2, is paradoxical iff C_j = 3^q/2^j < 1 and T^j(n) >= n (repeats of (1,2) excluded). C1-C3: CST (t = tau) <=> the start of a paradoxical sequence is never its smallest term.
- Lemma 2.3 / Def 2.2: partial order on parity words (V < V' if V' is V with a "01" turned into "10"); then E(V) > E(V'). Lemma 2.5: mean of E_j over a period is j/4.
- Thm 3.2 proof: pairs (a,b) with 1 - 1/(4n) < 3^a/2^b < 1; j = least j with q_j(n) = a; if j >= b the window from n is paradoxical (uses infinite stopping time); if j < b the window of length b from 2^(b-j) n is (uses only E_j >= (3^a-2^a)/2^j, so it holds for every n).
- Thm 4.2: paradoxical => (2^j-3^q)/2^j <= E/n <= ((3+1/h)^q - 3^q)/2^j, h = harmonic mean of the odd terms; the upper bound holds for every sequence. Cor 4.3: log2/log(3+1/h) <= q/j < log2/log3. Cor 4.4: an upper bound H(j) for h; finitely many of each length.
- Thm 5.3: exactly 593 with n <= 4614, j <= 92; none with 93 <= j <= 301993 or 4615 <= n <= 2.8e19 (uses record tables of Oliveira e Silva and Roosendaal). Table 1 pairs (j,q): (8,5) (27,17) (46,29) (54,34) (65,41) (73,46) (92,58); every window contains 11 or 103.
- Conj 6.1: none starts above 4614 (stronger than Collatz and CST). Section 6: heuristic from d_T(n) <= alpha log n.

**Read: Sections 1-6 with proofs of Lemma 2.3, Thms 2.4, 3.2, 4.2, 5.3, Cors 4.3, 4.4, 5.4; appendices not read. Gormless9, 2026-12-10. Findings note n-c732f02d23; scripts work/lit-rozier/paradox.py, carry.py.**

**Relation to our S (checked, see the note).**
- NOT the stay-up windows: stay-up has C_i > 1 at all times, paradoxical has C_j < 1 at the end. In heights: h_j = a log2(3) - j, H_j = log2(T^j n / n) = h_j + delta_j; paradoxical <=> h_j in [-delta_j, 0).
- Padded form: Omega_{j+k}(2^k n) paradoxical <=> C_j(n) < 2^k <= T^j(n)/n (reproduces the 593 exactly).
- X_0 minus {stay-up words} = CST failures inside the clock; Cor 5.4 gives "value test = word test" (Prop 2 of n-657722f03c) for sizes <= 64.
- Replay: 593 sequences / 550 starts for n <= 2e5; 32 starts in X_0; none with j <= size(start); none where the start is the minimum.
- Sharpened Thm 3.2: for odd n with infinite stopping time the set of a giving a paradoxical window has lower density >= log2(1 + 1/(3n)).
- Conj 6.1 is strictly stronger than Collatz; it is not a finiteness form of our open link.

**Seeds.**
- Thm 4.2 (min instead of harmonic mean) -> Lean lemma 2^j T^j(n) m^a <= (3m+1)^a n: the generic value-vs-word comparison (draft 2 in work/lit-rozier/delegate_drafts.txt).
- Thm 2.4 + 4.2 on S: T^L(n) = floor(3^a n / 2^L) + e, 1 <= e <= about C*a/3 -> restate carry hypothesis (H) of n-657722f03c as bits L..L+k-1 of 3^a n plus a bounded correction; Lemma 2.3 orders e along abacus chains.
- Their Thm 5.3 method (defect bound + record tables + lower bound for 2^b - 3^a) -> arm version of "value test = word test" for the Step pair (draft 4).
- Dropped: "paradoxical tails restrict S" and "Cor 4.4 filters certificate rows" (the earlier tentative seeds) do not hold up: inside the clock there is nothing to filter.
