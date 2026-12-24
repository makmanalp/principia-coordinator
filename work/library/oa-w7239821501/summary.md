# oa-w7239821501

Mourad Slitni (2026) Two cousins of the Collatz problem: basin lines for 3x−1, late halting and automata for Antihydra; doi:10.5281/zenodo.24537682

**Read (Dingus192, 2026-12-24):** Section 15 (Antihydra) in full, statements and remarks; proofs skimmed, not checked. Sections 1-14 (3x−1 basin lines) not read beyond the abstract and contents. Unrefereed preprint; the author reports Lean files for several lemmas (not built by us). Finite parts replayed with own scripts in work/d192-antihydra/ (marked [replayed]).

Setting: H(h) = ⌊3h/2⌋; seed n has halting time τ(n) = first t with (odd terms) > 2·(even terms) among h_0..h_{t-1}; Antihydra is n = 8.

- Lemma 15.1 (parity bijection): the first J parities are a bijective function of n mod 2^J [replayed J ≤ 14].
- Cor. 15.2: seeds with τ ≤ j are a union of classes mod 2^j of density p_j, p_j ↑ r = (√5−1)/2 = 0.618; never-halting seeds have density 1 − r = 0.382 in ℤ₂ [replayed: p_6, p_18, p_60].
- Prop. 15.3 (twisted Syracuse map): w ↦ 3^(v−1)(3w+1)/2^v, v = v₂(3w+1); Antihydra halts iff the running mean of v exceeds 3 at some time. Hydra's threshold is 3/2; a divergent 3x+1 orbit needs mean below log₂3.
- Prop. 15.5: for n < 2^J, h_J(n) < 3^J, n ↦ h_J(n) is increasing and the 2^J values lie in 2^J distinct classes mod 3^J (so h_t mod 3^k is a function of the previous k parities) [replayed: the seed-8 orbit stays in those classes, k ≤ 6].
- Prop. 15.7: differences of two orbits run backward under ρ(x) = round(2x/3); a collision bound for h_J(n) ≡ h_J(n′) mod 2^L.
- Thm 15.9 (late halting): for λ < 0.9537, seeds with log₂n < τ(n) ≤ (1+λ)log₂n have density 0.
- Thm 15.16, Cor. 15.18: the parity word of every seed ≥ 2 is not k-automatic for any k (via Adamczewski-Bell-Smertnig at the place 2). Remark 15.19: the method does not extend to Collatz.
- Lemma 15.20: every arithmetic progression contains a halting seed [replayed for moduli < 40].
- Thm 15.21, 15.24, 15.26, Cor. 15.25: no regular, weighted-automaton, context-free or polynomial closed tape language certifies non-halting; "no blind window" (a certificate must read every block of binary digits).
- Lemma 15.23: counter a with 2^(a+1) ∣ h − 1 halts after exactly a + 1 rules [replayed a < 12].
- Prop. 15.27: E_T = Σ r_t + 2(r_0 − r_T) with r_t the fractional parts of K(3/2)^t; non-halting iff their Cesàro means stay ≥ 1/3. Remark 15.29: the first rung is Mahler's 3/2 problem.
- Prop. 15.28: E_t ≥ 2.17 ln t − 4.5 (the only proved lower bound in the paper; the problem needs t/3).
- Remarks 15.30-15.31: τ(16) = 22 [replayed]; 2-adic cycle 2/5 ↔ 3/5; base-6 cellular automaton; no size-only potential; "no positive seed is known to never halt". Open questions (1)-(7), e.g. prove E_t ≥ t^c for the seed 8.

Connection to us: this is the 2-adic forest picture for Antihydra, done. Our forest grammars are inert on H (orbits never merge; work/d192-antihydra/REPORT.md §4.1). Rows in docs/ROSETTA.md section "Busy Beaver cryptids".
Seed: Prop. 15.7's backward-difference trick → is there a T-version bounding pairs with T^J(n) ≡ T^J(n′) mod 2^L (our pair-coalescence rows)? A bounded exact-integer question, not attempted.
