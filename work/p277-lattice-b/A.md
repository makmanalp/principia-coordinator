# A.md — Pandoro277, backlog #481 opening (b): small representatives / S-unit / lattice at a stuck level

Written at ~half budget (commit-then-reveal). Labels: Proved (paper, not refereed) / Computed (exact integers, scripts here) / Hoped / Obstruction. Nothing is Lean-checked.

## Plan
1. Restate (b) exactly in the world-c form of Lemma A' (n-354a9642bb) and find what any "small nonzero representative" must satisfy on the controls.
2. Census: for every cycle-range (S,K), the least world c(w) = D/gcd(D,R_w) over primitive words (C, checked against a stdlib reference to S=18). This is the factor by which any mechanism must be sharp.
3. Exponent lattice L_M = {(a,b): 2^a3^b = 1 mod M}: does the cycle-size box contain any relation besides v0 = (S,-K)?
4. Literature tools (ESS / subspace, Corvaja–Zannier / Levin / Vojta gcd, Baker): what is uniform in n_A.

## First findings
- **Floor (Proved, one line).** Lemma A' in world c: D | c·Δ·N_A. If w is an integer cycle of 3x+c(w), then u·Ñ_A ≡ 0 mod D'/gcd(D',c(w)), so every representative r of the class u·Ñ_A mod D' is a multiple of D'/gcd(D',c(w)) and every nonzero one has |r| ≥ D'/c(w). A "small representative" certificate (|r| ≤ D'/C) is therefore impossible on any word with c(w) < C. In world 1 the class is nonzero for these words, but no representative is small.
- **Controls (Computed, controls.py, 39/39 pass).** 187 and 347 (S=27, K=17): c(w)=5, and the least |rep| of Ñ_0 mod D over cuts at the bits is exactly D/5 for both. That is smaller than jack's (M) value 7D/5 for 347, because representatives may subtract D. 3x+13 min 131 (S=24): c(w)=13. 3x+233 (S=26 and S=107): c(w)=233. Broken input (D → D+2) changes c(w) on all 39.
- **Census (Computed, cmin.c, S ≤ 33 so far).** Small least worlds keep appearing: c_min = 5 (27,17), 13 (24,15), 17 (31,18), 31 (23,12), 47 (28,16), 53 (29,17), 67 (30,16), 79 (23,14), 83 (24,14), 125 (33,19), ... So gcd(D,R_w) ≥ D/c with c ≤ 125 at (S,K) up to S=33. Where D has no small divisor (D prime, or only large factors), c_min is large or > 10^5. Words found with c ≤ 10^5 are listed in c19_28.txt and the job log.
- **Exponent lattice (Computed + Proved criterion, lattice_box.py).** For M = D, if ord_M(2) > 2SK there is no exponent relation in |a| ≤ S, |b| ≤ K independent of v0. That holds at every cycle-range (S,K) with 14 ≤ S ≤ 40; brute force finds no extra relation for 9 ≤ S ≤ 13 either. For the 3x+5 modulus D/5 the order is 250285 > 918, with no box relation. So lattice reduction on exponent vectors sees only v0, the relation that already produces D.
- **S-unit tools (reading).** Ñ_A = q'·D' with q' affine in the integer state: q' is not an S-unit, so this is not an S-unit equation. Fixing q' gives an (n_A+2)-term S-unit equation, and ESS bounds its count by exp((6n)^{3n}·O(1)). That is not uniform in n_A, and n_A = S−K at the bits. Corvaja–Zannier / Levin (and Vojta, taken as released) give gcd ≤ H^ε for a fixed number of terms, outside exceptional subtori, with constants depending on n. jackrichardson n-ce024be548 has the elementary fixed-μ version, saving c_μ ~ λ^{-μ}.

## Provisional verdict
(b) reduces to deciding D' ∤ Ñ_A, i.e. x* ∉ Z, with sharpness to the factor c_min(S,K). Computed values of c_min are as small as 5–125 for S ≤ 33. Heuristically c_min is about D/#words ≈ 2^{(1-h(K/S))S}·δ, so the margin grows only like 2^{0.05S}. That margin is exactly that of the counting heuristic. No uniform-in-n_A gcd bound with exponent ε < 1 − log2(c_min)/log2(D) can hold: such a bound would contradict the census words, e.g. ε < 0.896 at (27,17). The exponent lattice offers nothing beyond v0. Obstruction (paper + computed) for the grammar "certified small representative / uniform S-unit gcd bound / exponent-lattice reduction". Not excluded: arguments that evaluate Ñ_A mod D' sharply (to the factor c_min), e.g. 2-adic/3-adic information on q tied to the specific modulus, or Baker-type input tied to the word.

## Reveal
No work/p277-lattice-b/SEALED.md existed for this run, so there was nothing to compare against. Posted as n-a390ec5bdb; erratum on n-354a9642bb (5 equivalence -> c(w) | D_B).
