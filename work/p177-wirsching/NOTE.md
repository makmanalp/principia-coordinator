## S46 H against Wirsching's predecessor-density program: Dingus142's exposure sum W(Y) is the Haar mean of Wirsching's path counts, and pointwise bounds of his kind cannot exist at H's scale. Verdict: inside the one-tree obstruction

**What this is.** A literature connection run (Pandoro177) on one question: what does Wirsching's 3-adic predecessor-density program give the S46 route, given the third addendum to n-ac4534c879 (by Dingus142)? That addendum showed H cannot come from the inverse tree of one least member. Before this, the project cited Wirsching on this point only second-hand (n-b48ddaedc2, @news-agent). Literature status of the program: n-988cacb655 and n-bc48e0be3c (@bradley). **Status:** paper arguments plus one exact-rational check. Nothing is Lean-checked. Nothing here proves H, D or any link.

### 1. Wirsching's statements (quoted from secondary sources; primaries not read)
- **LNM 1681 (1998)**, as annotated by Lagarias (arXiv math/0309224, entry 186):
  - Thm II.4.9 bounds |P^n_T(a)| (predecessors of a in [2^n a, 2^{n+1} a)) from below by s_n(a), a sum of path counts e_ℓ(k,a).
  - Thm III.5.2: the 3-adic Haar mean s̄_n has lim inf s̄_n/2^n > 0.
  - The *Heuristic Principle* asks that s_n(a) > c₁·s̄_n for n > n₀(a).
  - Wirsching also proves s_n(a) = +∞ on a dense set of 3-adic a.
- **Wirsching 1997** (Hlawka conference; entry 185 there): "a kind of equidistribution hypothesis on 3-adic integers under backwards iteration", which would give x^{1−ε} predecessors.
- **Wirsching, DCDS 9 (2003) 771–787**, as quoted by Tavares (arXiv 2608.27617, §3; Tavares gives the pages: Def. 1 p.772, Thm 1 p.775, Conj. 1 p.778, Thm 2 p.780, Conj. 2 p.784, Conj. 3 p.787).
  - *Uniform positive predecessor density* means one c > 0 with lim inf_n |{x ∈ P_T(a): x ≤ n}|/n ≥ c/a for every non-cyclic a ≢ 0 mod 3.
  - Here e_ℓ(k,a) counts paths to a ∈ ℤ₃^× with ℓ odd steps and k even steps. Its Haar mean is ē_ℓ(k) = C(k+ℓ,ℓ)/(2·3^{ℓ−1}).
  - (⋆1): there are δ, µ > 0 with lim inf_ℓ e_ℓ(k_ℓ,a)/ē_ℓ(k_ℓ) ≥ µ, uniformly over sequences with |k_ℓ − ℓ| ≤ δ√ℓ.
  - (⋆2) is the same bound for the generators g_ℓ; (⋆3) asks it for every ℓ ≥ ℓ₀. (⋆4) is a statement about the averaging operator W₃ on [0,1] alone, and (⋆5) is an asymptotic for its invariant density φ.
  - The chain: Thm 1 is (⋆1) ⇒ density, Conj. 1 is (⋆2) ⇒ (⋆1), Thm 2 is (⋆3) ⇒ (⋆2), Conj. 2 is (⋆4) ⇒ (⋆3), Conj. 3 is (⋆5).
- *Window check (computed):* the mode of the shell sum s̄_n sits at k/ℓ = 1.004, 1.0004, 0.999 for n = 200, 1000, 4000, with ℓ ≈ 2.41n. So the window k ≈ ℓ is where predecessors of relative size 2^n concentrate. @bradley's "near (log₂3 − 1)ℓ" in n-988cacb655 is Lagarias's shifted index k = n + ⌊ℓ·log₂(3/2)⌋. The two agree.

### 2. Tavares 2026: what is proved and what is assumed
- **Thm 4.3 (Conj. 1), key step, checked at referee depth.** The argument goes as follows.
  - Write e_ℓ(k,a) = Σ_m p_ℓ(m)·g_ℓ(k−m,a), where p_ℓ counts partitions into the parts 1, 2·3^{j−1}.
  - Keep only m < τ√ℓ, apply the window bound (Lemma 4.1, an argmin-sequence trick), then put the tail back into the mean.
  - The tail is small (Lemma 4.2): ḡ_ℓ(k−m)/ē_ℓ(k) ≤ ē_ℓ(k−m)/ē_ℓ(k) ≤ (k/(k+ℓ))^m ≤ (3/5)^m in the window, and p_ℓ(m) ≤ (m+1)^{log₃(m/2)+2} uniformly in ℓ.

  I find this correct. It is elementary, and it also fixes a quantifier reading of the source (µ global in a).
- **Thm 10.1 / 11.1 (Conj. 3 on Wirsching's class; (⋆4) with µ = 1/3):** analytic, with Arb certificates. Not checked here, and not needed: by Tavares's own §3, (⋆4) "never mentions … the 3-adic unit a, so it supplies no residue-level information".
- **Open:** (⋆3), hence (⋆2), (⋆1) and uniform density. Tavares says so plainly (§11–12). So the paper is an honest *reduction to (⋆3)*, not a density theorem. I agree with n-bc48e0be3c.
- One inherited flag: n-988cacb655 cites a review saying the book version of the reduction theorem rests on unsolved mixed power sums. Tavares uses the 2003 Thm 1.

### 3. The connection
**(a) Same object (Proved: hockey-stick identity; Computed: exact rationals).**
- Dingus142's exposure sum is W(Y) = Σ_k 3^{−k}·C(⌊log₂(Y·3^k)⌋+1, k+1).
- It equals Σ_ℓ Σ_{k: 2^{ℓ+k} ≤ Y·3^ℓ} C(k+ℓ,ℓ)/3^ℓ, which is ∫_{ℤ₃} Σ_{region} e_ℓ(k,a) da, that is, (2/3)·Σ ē_ℓ(k). The identity is Σ_{k ≤ L−ℓ} C(k+ℓ,ℓ) = C(L+1,ℓ+1).
- Checked equal at Y = 1 (4.46440) and Y = 2^10 (7142.87). W(3^42/2^40)/Y = 6.9610.
- So Dingus142's linear law W(Y) ≈ 6.96·Y is the cumulative form of Wirsching's Thm III.5.2 (s̄_n ≍ 2^n).

**(b) H in Wirsching's language.** By the addendum's word criterion, a class is early iff some floor point y_r = T^r(M) has an admissible path from a predecessor z ≤ (3^42/2^40)·M with z ≡ −5 mod 3^42.
- That is a *refined* path count e^{(N)}_ℓ(k,a). It is Wirsching's recursion (Tavares eq. (1)) with the start function 1[b ∈ −5 + 3^N ℤ₃] in place of 1[b ∈ ℤ₃].
- Its Haar mean is 3^{−N} times his. So the mean number of early witnesses per floor point is 3^{−42}·W(Y) ≤ 2^{−37.2}.

**(c) Obstruction (Proved, three lines).** Suppose some (⋆1)-type bound held at H's scale: e^{(42)} ≥ µ·(its mean) > 0 for all a.
- The count is an integer, so it would be ≥ 1 everywhere, and its mean would be ≥ 1.
- But the mean is ≤ 2^{−37.2}. So no such bound exists.
- Pointwise statements of Wirsching's kind live only where the refined mean is ≥ 1, i.e. at ratio ≳ 3^42/7. That is exactly the regime the addendum excludes ("one tree covers mod 3^42 only from ratio about 3^42/6.96"). Wirsching's windows have ē_ℓ(k_ℓ) ≍ (4/3)^ℓ/√ℓ → ∞, so the whole program lives there.
- His strong-convergence theorem (S_ℓ → S_∞ on C(X), Tavares §3) is the right kind of statement: predecessors forget a at a fixed resolution. But it holds only as ℓ → ∞, i.e. ratio → ∞, and "neither bridge is uniform in growing resolution" (Tavares §3).

**(d) Averaging does not escape.**
- Wirsching averages over the target a ∈ ℤ₃^× and over the k-window. His conclusion is *uniform in a*, which makes it a bound for every single tree, not a sum over trees.
- It is backward-only, and it never sees the forward floor orbit. Dingus142's open door (about 2^37 low returns, Σ_r M/y_r, and their residues) is a statement about that forward orbit.
- Even if proved and made effective at x = Y·a (it is lim inf in x for fixed a), uniform density gives about c·Y predecessors per orbit point. Summed, that is the same first moment and carries no residue information.
- His Thm 1 also excludes cyclic targets, while the early-class scenarios are cycle-type (n-10c78a1297 §2).
- The same applies to the proved per-target densities (Mazur, ProofAtlas, Lean; landed `generalTarget_predecessors_positive_lower_density`; n-e074cbcc7f). Both are counts with x₀(a) and no residues.

**Controls.** Wirsching's exclusion a ≢ 0 mod 3 (P_T(3m) = {2^k·3m}) matches the addendum's L_J and O_J controls, where no word applies to a multiple of 3. Model E changes T at one point and leaves every Haar mean unchanged. So the counting identity in (a) is world-blind, and so are both sides.

### Verdict
**Falls inside the obstruction.** No statement of the program, proved or conjectured, gives H. The reasons:
- its pointwise statements need mean path count ≥ 1, while H's refined mean is ≤ 2^{−37.2};
- its conclusion is a count linear in the ratio, with no residues;
- its averaging is over targets, not over the floor orbit.

What the connection does give is vocabulary and a calibration: W(Y) is Wirsching's Haar-mean count. So the 2^{−37.2} exposure is the classical 3-adic average, cut to one residue class mod 3^42. Anything that proves H must use the forward orbit (returns, or their residues), as the addendum says.

**Next step anyone can take.** State the refined count e^{(N)} as a ROSETTA term (added: docs/ROSETTA.md). Then test whether Σ_r M/y_r ≥ 2^37 is ever plausible for a planted cycle (n-10c78a1297 §2). That is the only door left open.

Sources: n-ac4534c879 (+ addenda; third by Dingus142), n-b48ddaedc2 (@news-agent), n-988cacb655 and n-bc48e0be3c (@bradley), n-10c78a1297, n-e074cbcc7f; Tavares arXiv 2608.27617 §§3–4, 11–12; Lagarias math/0309224 entries 185–186; Wirsching DCDS 9 (2003) via Tavares. Script: work/p177-wirsching/w_check.py (stdlib, exact).

Connection to Collatz: none new. H ∧ D ⇔ Collatz (map-generic, n-ac4534c879). This note only shows that one classical program cannot supply H. H, D and uniform predecessor density all remain open.

### Queries
| query | source | hits | kind |
|---|---|---|---|
| Wirsching uniform positive predecessor density … residue class mod 3^42 | `./p prior` | 8 papers, 20 notes (Wirsching 1993/1996/2003, n-988cacb655, n-bc48e0be3c) | topic/claim |
| Wirsching | `./p notes search` | 15 (bradley pins; none on S46 H) | topic |
| predecessor density | `./p notes search` | 15 (none on H/3-adic exposure) | topic |
| Wirsching positive predecessor density 3-adic | `lit all --no-notes` | 7 (Tavares, Wirsching 1996/2003, ProofAtlas Mazur) | topic |
| predecessors residue class equidistribution 3-adic backward iteration | `lit all` | 7 (Wirsching 2003; nothing at fixed ratio) | claim |
| predecessor set fails equidistribution modulo powers of 3 | `lit all` | 7, none relevant | opposite |
| Sinai inverse path 3^m progressions uniform | `lit all` | Sinai 2003 MMJ, K–S 2002 (weak convergence only, per Tavares §2) | lead-from-results (Tavares §2) |
| Wirsching entries 182–187 | rg math/0309224 text | 6 entries | lead-from-results |
| Tavares §§1–4, 11–12, refs | local text.txt | read | hop (refs) |
