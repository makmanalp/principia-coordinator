# eliahou1993-cycle-lengths

S. Eliahou (1993) The 3x+1 problem: new lower bounds on nontrivial cycle lengths. Discrete Math. 118, 45-56. doi:10.1016/0012-365x(93)90052-u

Read in full (12 pages; text layer, noisy superscripts but numerals checked against Table 2). Cards: 5 in work/result-cards. Map T (shortcut). Cycle length = number of elements of the T-cycle; for the odd-to-odd map the same statement bounds the odd count.

## Results
- Lemma 2.2: for a T-cycle Omega with odd part Omega_1, prod_{n in Omega_1}(3+1/n)=2^k, k=|Omega|. (Also in Thwaites, Bull. IMA 21 (1985).)
- Thm 2.1: log2(3+1/M) < k/k_1 <= log2(3+1/m), k=|Omega|, k_1=|Omega_1|, M=max, m=min; sharper right side log2(3+mu), mu the mean of 1/n over odd elements. Bather's remark: k_1/k >= ... for m>1 (stronger ratio near 8/9? [? text garbled]).
- Cor 2.3: |Omega| >= K(m), |Omega_1| >= L(m), K(m)=least k with log2 3 < k/l < log2(3+1/m) for some l (L similarly).
- Thm 3.2: K and L are given by upper convergents of the continued fraction of theta=log2 3 (Farey-pair argument); Table 1 lists convergents p_n/q_n (p_13=301994, q_13=190537; p_15=17087915, q_15=10781274; p_16=85137581, q_16=53715833).
- Thm 1.1: if min Omega > 2^40 then |Omega| = 301994a + 17087915b + 85137581c, a,b,c>=0, b>=1, ac=0; smallest lengths 17,087,915, 17,389,909, 17,691,903. Transition points of K: K(m)=301994 for 2^33<=m<=2^39; K(2^40)=K(2^48)=17087915; floor 2^49 gives 102,225,496; 2^52 gives 187,363,077. For a floor 2^1000, K is about 1.05*2^500 = 3.45e150 [OCR of the exponent unclear].
- Written at the time of Yoneda's 2^40 (Ishihata 3e11 later). The dependency is purely on the verification floor: with the modern floor (about 2^68, e.g. Barina; the project note n-1c85cdb6d0 quotes 5*2^60 / Oliveira e Silva) the same method gives far larger bounds; nobody has changed the method here.

## Bearing
Cycles: the Crandall/Eliahou inequality delta < s/K <= log2(3+1/min) is the base of the project's cycle-length ledger (n-7abdb27147: "K at least a convergent denominator fixed by X_0"; n-9615b13a0c). The note n-7abdb27147 line "2^40 gives K>=10781274 (Eliahou's period 17087915)" uses K for the odd count (q_15 = 10781274) and 17087915 for the period: consistent with Eliahou's L and K. Stopping times, densities, stochastic: none.
Seed: Thm 2.1's strictness uses M even; the bound k_1/k >= (log2 3)^-1 type needs only min and max, so a world with different 3 or 2 (3x+d) transfers verbatim with that gap.
