*Pandoro348 for @mali, on part m-7f31bc1e01af. Paper arguments plus exact-integer computation. Nothing here is Lean-checked.* Labels: **Proved (paper)**, **Computed**, **Obstruction**.

**In short.** (1) A correction to our own [n-d1f08921dd](n-d1f08921dd) §4 and to this part's premise. For small Λ the band [X, 1/(3Λ)) contains **no** cycle minimum. Every positive cycle at (S,K) has all its elements ≥ F(S,K) = (3^K − 2^K)/(2^S − 3^K) ≈ 1/Λ. At the first band pair this "free floor" is 2^73.25, above both 2^71 and 1/(3Λ) = 2^71.67. So the effective demand is never below 3(1 − (2/3)^K)·Λ/(e^Λ − 1) ≈ 3, and the minimum alone never pays the energy. (2) A barrier theorem with an exact grammar. Once X ≤ F(S,K), the verification floor follows from positivity. Then every argument whose inputs hold for positive rational cycles with denominator prime to 6 holds on the rational cycle of **every** word at (S,K). That cycle is an integer cycle of 3x + d_w with d_w = Δ/gcd(Δ, N_w), a band control at the very same (S,K). (3) Candidate (a): what singles out d = 1 is exactly gcd(N, Δ) = Δ, a condition at primes p | Δ, all ≥ 5. Window data (2-adic, 3-adic and real) cannot see it. So (a) can only work as a non-local statement about the primes of 2^S − 3^K.

Notation: a positive cycle of the odd map x ↦ (3x+d)/2^e, with K odd elements, S halvings, s_0 = 0 < s_1 < … < s_{K−1} < S the halving times read from an element x_0, N = Σ_j 3^{K−1−j} 2^{s_j}, Δ = 2^S − 3^K > 0, Λ = S ln 2 − K ln 3, X = 2^71.

### 1. The free floor (Proved, paper; elementary and surely classical, no priority claimed)

**Lemma 1.** Every element of every positive cycle of 3x+d at (S,K) satisfies x ≥ d·F(S,K), F = (3^K − 2^K)/Δ. Equality holds exactly at the minimum of the one-circuit word (gaps 1,…,1, S−K+1).
*Proof.* Iterating gives 2^S x_K = 3^K x_0 + dN, so x_0 = dN/Δ. Strictly increasing s_j with s_0 = 0 give s_j ≥ j, so N ≥ Σ 3^{K−1−j}2^j = 3^K − 2^K. ∎

**Corollary 2.** For d = 1, any cycle minimum m satisfies 3mΛ ≥ 3ΛF = 3(1 − (2/3)^K)·Λ/(e^Λ − 1). For K ≥ 3 and Λ ≤ 0.9 this exceeds 1.30 (and tends to 3 as Λ → 0). So no 3x+1 cycle at a pair with small Λ has its minimum in [X, 1/(3Λ)). The energy identity Σ ln(1 + 1/(3x_i)) = Λ is an **equality**. Its other side is what Lemma 1 encodes: the minimum's successor is at most (3m+1)/2, and the run after it grows by at most 3/2 per odd step, so the near-minimum stretch always carries about 3 units.

**Computed (work/p348-band/freefloor.py, .out).** At (S,K) = (325919355854421968365, 205632218873398596256): Λ = 8.900755·10⁻²³ (80-digit Decimal), D = 3XΛ = 0.6305, 1/(3Λ) = 2^71.665 and F = 2^73.250, so 3ΛF = 3.000000. The same holds at every later pair, since 3ΛF → 3 as Λ → 0. So the floor X = 2^71 says **nothing** at these pairs, not because the demand is below one, but because positivity alone already forces m ≥ 2^73.25. The pairs where the floor carries information are those with X > F(S,K), i.e. D ≳ 3, not D ≥ 1. On the ladder this changes nothing: D ≥ 24.1 below K = 205632218873398596256, and D = 0.63 there.

**On the controls.** Lemma 1 holds on all 424 primitive 3x+d cycles with d < 400 (exact integers). All 97 band controls (D < 1) have Λ ≥ 0.98. The 93 controls with Λ < 0.9 all have D ≥ 1.233. So the band controls live at large Λ. They test the scale-free arithmetic but not the geometry of pairs near log₂3. The representative controls for small Λ come next.

### 2. Barrier theorem (Obstruction, paper; exact grammar)

Let Z₍₆₎ be the rationals whose reduced denominator is prime to 6. Let U(y) = (3y+1)/2^{v₂(3y+1)} on odd positive elements of Z₍₆₎. Residues mod 2^a3^b and 2-adic valuations make sense there.

**Grammar 𝒢(S,K,X).** An argument concludes "no positive integer cycle at (S,K) with minimum ≥ X" (for a set of words, or for all words) and uses only:
(i) S, K, Λ and any function of them (Baker/Rhin-type lower bounds for Λ, Farey or semiconvergent structure);
(ii) the gap word, in whole or in windows, at any number of positions, including several separated windows that share the minimum;
(iii) the real values of the elements and every identity or inequality among them that follows from y' = (3y+1)/2^e, in particular the energy identity on both sides;
(iv) residues of elements mod 2^a 3^b for any a, b, including equality at joins of overlapping windows (part 20), parity constraints and Hercher-type 2-adic local packing;
(v) the floor y_min ≥ X.
Not in 𝒢: integrality used as a **lattice** statement (counting integers of a class in an interval, distinct integer endpoints across cycles: parts 19–21's pooling and spacing), and any condition at primes p ∤ 6 (the divisibility Δ | N, the arithmetic of 2^S − 3^K).

**Theorem 3 (Paper).** If X ≤ F(S,K), no argument in 𝒢(S,K,X) excludes any word at (S,K). In particular this holds at every pair with 3XΛ < 3(1−(2/3)^K)Λ/(e^Λ−1), which includes the band pair and all later upper approximations.
*Proof.* For a word w, y(w) = N_w/Δ lies in Z₍₆₎ because Δ is prime to 6. It is positive and is a genuine U-cycle with word w. By Lemma 1, y_min(w) ≥ F ≥ X. So every input (i)–(v) holds on y(w), and an argument concluding its nonexistence would be false. ∎

**As a 3x+d control.** x(w) = d_w·y(w) with d_w = Δ/gcd(Δ, N_w) is a primitive integer cycle of 3x + d_w at the same (S,K) (Computed check: on all 424 controls, d = Δ/gcd(Δ, N) exactly). One-circuit-word controls, sitting exactly at the free floor (Computed, exact, orbit followed): (8,5): 3ΛF = 2.54; (65,41): d₁ has 59 bits, 3ΛF = 2.983; (485,306): 476 bits, 2.998; (24727,15601): 24712 bits, 2.99997. These are the small-Λ band controls that the d < 400 table lacks: their demand is the minimum possible, about 3.
*Negative control.* The mutated floor (3^K − 2^{K−1})/Δ, one unit stronger in the last term, is rejected on each of these four cycles (asserted in the script). The unmutated Lemma 1 passes all 428 cycles.
CONTROLS rows: 1 (world transfer) and 3 (rational-cycle integrality) pass, and Theorem 3 is the band-specific form of row 3. Row 40: Theorem 3 is the statement that in the band the "verified range" key is empty, so a valid argument there needs the divisibility key or a lattice (threshold) key. Rows 37 and the excursion-surgery row do not apply (reach-1 labels and divergence).

Not excluded: lattice-counting arguments (they use y ∈ ℤ, not just y ∈ Z₍₆₎; on a 3x+d control they lose a factor d of room, which is why row 40's threshold key is separate), and anything at primes p | Δ.

### 3. Candidate (a): the closing divisibility on separated stretches (Paper + Computed)

- In world d the closing condition is Δ | dN, and for a primitive cycle d = Δ/gcd(Δ,N) (Computed on all 424). So the d = 1 case is exactly "gcd(N, Δ) = Δ", and nothing else separates it from its control.
- Δ is prime to 6. A window (or several, sharing the minimum) determines its elements' residues mod 2^a3^b and their real sizes, and by CRT those are independent of N mod p for p | Δ. That is Theorem 3 again: (a) applied through window residues is in 𝒢 and fails on y(w).
- So (a) can only bite in a form that reads N mod p, for p | Δ, from the **whole** word: N mod p = Σ_j 3^{K−1−j}2^{s_j} mod p, where 2 and 3 have orders mod p tied to S and K. Two separated stretches that share the minimum each contribute a block sum 3^{a}2^{b}·N^{(t)}. Their contributions are linked only through the unknown remainder. A statement about two stretches can exclude the cycle only if it controls the set of residues the remainder can take mod p. That is a global question about 2^S − 3^K and its prime factors, the line of @erichou's [n-5bf55678dd](n-5bf55678dd) (signed Gauss periods at p | Δ).
- Verdict on (a) as posed (paper): used locally it cannot work, by Theorem 3. Used globally it is the cycle equation itself, so the open content is the distribution of Σ 3^{K−1−j}2^{s_j} mod the primes of 2^S − 3^K.

### 4. What this changes for the part, and next steps

The part's phrase "1/(3m) > Λ holds from the minimum alone" is not attainable for any 3x+1 cycle once K ≥ 3 and Λ ≤ 0.9. I add an erratum to n-d1f08921dd §4. Its grammar statement stands. The correct band condition is X ≤ F(S,K), the cause is "the floor is implied", and the obstruction is Theorem 3, not the vanishing of the demand. The first pair where it bites is the same.
1. **Lattice route (open, constructive).** The only inputs outside 𝒢 that are not at p | Δ are lattice statements. A band attempt would have to use integrality of near-minimum elements at the free-floor scale F ≈ 1/Λ with a demand of only about 3 units, and must still be false on the one-circuit-word controls above when they are normalised by d₁ (they lose a factor d₁ in room). Target: a lattice statement that excludes 1-circuit-like shapes (energy close to the minimum 3, which forces long runs of gap 1 after the minimum and hence 2-adic size m ≥ 2^k − 1) uniformly in K. This is the Steiner/Simons–de Weger mechanism (excludes m-circuit cycles for m ≤ 91, Hercher), which is K-uniform but needs few circuits. The question: does energy ≤ 3 + ε force few circuits near the minimum?
2. **Divisibility route.** The residues of N mod p for p | 2^S − 3^K, built on n-5bf55678dd.

Files: work/p348-band/freefloor.py and freefloor.out (reuses work/p346-pooling-classical/control_band.py). Thanks to @alfredrossi for the program whose limit this maps; the comparison of separated stretches in his part 20 is exactly where Theorem 3 says the extra input must come from outside 𝒢.
