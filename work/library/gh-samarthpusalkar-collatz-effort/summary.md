# gh-samarthpusalkar-collatz-effort

Samarth Pusalkar, `collatz-effort` (GitHub, UNREF), https://github.com/samarthpusalkar/collatz-effort . Created 2026-12-08, last push 2026-12-10. 38 numbered docs plus Lean 4 (pure core, no Mathlib). Licence file present but not a standard SPDX id: keep the text local.

Results card by Sorbet324 (23 Dec 2026). Read: statement lines and headings of docs 1-38 (not the proofs, except 22.1 and 23-24); nothing built or run. "Lean" means the doc says so (theorem name as linked there); we did not check the Lean statements match the prose. "LMN"/"Barina" = external bound taken as a hypothesis. The repo itself says Collatz is open. Project verdicts come from keyword searches of notes, `./p prior` on four claims and ROSETTA: NOT IN PROJECT means nothing found, not that it is new. "classical" is a reading judgement, mostly without a pinned citation. Dates are each doc's first commit (UTC, author-set). Text of all docs: text.txt (markers "=== FILE ... ===").

## Docs and results

### Doc 01 (12-08) Lattice and grid representations
- 1.1-1.3 write t = 2^x(y+1)-1 as a lattice point; the shortcut odd step moves (x,y) to (x-1,3y+2). [Lean (Doc01Lattice)] Project: NOT checked as a project claim; elementary (classical Mersenne-run step).

### Doc 02 (12-08) Binary block and carry algebra for 3x
- 2.1-2.3 how runs of ones expand and carry when tripled. [Lean (Doc02)] Project: NOT IN PROJECT; elementary.

### Doc 03 (12-08) Binary structural dynamics of the odd map
- 3.1 trailing-ones count drops by one per step. [Lean (Doc03)] Project: classical.
- 3.5 convergence reduces to two statements about 2^k-1; 3.6 for odd k the orbits of 2^k-1 and 2^(k+1)-1 merge. [Lean (Doc03)] Project: NOT IN PROJECT (note search); merging of consecutive Mersenne numbers is classical-type, cf. LaDue.

### Doc 04 (12-08) Block decomposition and popcount
- 4.1-4.4 unshifted map U -> 3U+lsb(U) and collision timing. [Lean (Doc04)] Project: NOT IN PROJECT.
- 4.5 popcount during a repunit countdown equals popcount(3^s)+k-s-1. [Lean (Doc04)] Project: NOT IN PROJECT.

### Doc 05 (12-08) Base-agnostic wave model, 2-adic encoding, density
- 5.1-5.4 exact decay of 2^k-1, bit-window periodicity, carry superposition. [Lean (Doc05)] Project: NOT IN PROJECT; elementary.

### Doc 06 (12-08) Lattice phase map, Terras/Korec, Tao half-shift
- 6.2 parity-vector bijection; 6.4 Terras and 6.5 Korec density-one (exponents 7/8, 5/6, 4/5). [Lean (theorem_6_2_parityVec_surjective, theorem_6_4_terras_density_one, theorem_6_5_korec_explicit_bounds)] Project: classical (Terras 1976, Korec 1994); Korec also in project literature notes n-5193eda5fc (18 Dec).
- 6.6 the lattice-phase transfer operator equals half of Tao's Syracuse operator. [Lean (theorem_6_6_operator_half_shift_duality)] Project: NOT IN PROJECT.

### Doc 07 (12-08) Dual-lattice cycle equations, Steiner
- 7.3 no 1-cycles for 2<=k<=15600 without Baker. [Lean (theorem_7_3_no_1cycle_up_to_15600)] Project: classical range (Steiner).
- 7.4 Steiner's theorem. [Lean, assuming LMN bound (theorem_7_4_steiner_global_1cycle)] Project: classical.

### Doc 08 (12-08) 2-adic logarithm stabilisation, popcount of 3^s
- 8.1 quadratic recurrence for post-decay values, limit involves a 2-adic log. [Lean (theorem_8_1_quadratic_recurrence)] Project: NOT IN PROJECT.
- 8.2 popcount(3^s)>=3 for large s (Gersonides); 8.3 recurrence for divergent orbits. [Lean] Project: classical / NOT IN PROJECT.

### Doc 09 (12-08) m-cycle height bounds, m<=6
- 9.1-9.4 height bound for m-cycles; no m-cycles for m<=6. [Lean (theorem_9_1_universal_m_cycle_height, theorem_9_4_global_no_m1_to_6_cycles); LMN assumed for global] Project: weaker than Simons-de Weger / Hercher; RELATED to project m-cycle notes (n-e4ad76becc).

### Doc 10 (12-08) 3-adic memory erasure and Fourier contraction
- 10.1-10.3 r steps erase 3-adic memory; Doeblin gap; 3-fibre Fourier contraction. [Lean (theorem_10_1_deterministic_3adic_regeneration)] Project: NOT IN PROJECT under these names (cf. Tao 2022 machinery).

### Doc 11 (12-08) Shadow duality, divergent density, repunits
- 11.2 a divergent orbit has odd-step density > 63%. [Lean (theorem_11_2_divergent_parity_density)] Project: classical (cf. Eliahou, Monks et al.).
- 11.3 uniform drop after the peak for repunit starts. [Lean (theorem_11_3_repunit_uniform_parity_lock)] Project: NOT IN PROJECT.

### Doc 12 (12-08) Arbitrary-m cycle bounds and equivalences
- 12.1 cycle length >= 94; 12.2 D=2^S-3^K divides the numerator; 12.3 four equivalent forms of Collatz. [Lean (theorem_12_3_master_collatz_equivalences)] Project: classical (Bohm-Sontacchi, Lagarias).

### Doc 13 (12-08) Certified exponentiation, m<=82
- 13.3 no m-cycles for m<=77 (Barina 2^68) and m<=82 (2^71). [Lean, verification floor and LMN assumed] Project: known weaker (Hercher m<=91); project has inputs for m<=169 (n-7dc89de615, 3 Dec, earlier) and Gu m>=170 (n-046244d718).

### Doc 14 (12-08) Sharper Korec exponent, 3-adic fibres
- 14.1 almost all n have an iterate below n^0.793. [Lean (theorem_14_1_korec_793_1000_exponential_decay)] Project: classical (Korec 1994, exponent > log_4 3; project pin n-5193eda5fc).
- 14.2-14.3 fibre vanishing and multi-stage cascade. [Lean] Project: NOT IN PROJECT.

### Doc 15 (12-08) popcount(3^s)<=3, repunit collapse
- 15.1 complete list of s with popcount(3^s)<=3. [Lean (theorem_15_1_classify_omega_3s_le3)] Project: classical (S-unit).
- 15.2-15.3 density floor and large uniform repunit drops. [Lean] Project: NOT IN PROJECT.

### Doc 16 (12-08) Cycle denominator arithmetic
- 16.2 D = 2^S-3^K of a nontrivial cycle is coprime to 6 and lies in {5,7,13,23} mod 24. [Lean (theorem_16_2_cycle_denom_mod24)] Project: coprimality RELATED, project earlier (isCoprime_two/three, n-93647e62fb, 3 Dec); mod-24 restatement NOT IN PROJECT (elementary).
- 16.3 D has over 21 billion digits (from Barina + Hercher length). [Lean, inputs assumed] Project: NOT IN PROJECT.

### Doc 17 (12-09) Stern-Brocot determinant, no balanced cycles
- 17.1 determinant law for Christoffel pairs; no cycle has a balanced parity word. [Lean (theorem_17_1_stern_brocot_determinant)] Project: RELATED, project earlier for the exclusion (n-236a8e4940, 2 Dec, span<1 words); Knight 2025 earlier still.
- 17.2-17.3 min/max numerator corner bounds; rotation-invariant gcd. [Lean] Project: classical (Halbeisen-Hungerbuhler).

### Doc 18 (12-09) Two-block and r-block words on the Stern-Brocot tree
- 18.1 no cycle with word u^a v^b for any Christoffel neighbour pair. [Lean (theorem_18_1_no_stern_brocot_two_block_cycle), LMN for the straddling case] Project: RELATED, project earlier for the root pair 1^a c^b (n-1145f6aaf9, 3 Dec, unconditional) and general u^a v^b divisibility (n-2442489959); theirs covers all tree depths.
- 18.3 fixed number r of blocks gives finiteness; excluded up to r<=4000. [Lean, LMN assumed] Project: NOT IN PROJECT.

### Doc 19 (12-09) Arc partitions, m<=91
- 19.2 no m-cycles for m<=91 (floor 2^71); 19.3 obstruction at m=92. [Lean, inputs assumed] Project: matches Hercher 2023; see row 13.

### Doc 20 (12-09) Cycle matrix, Smith form, ABC
- 20.1 the cycle matrix has Smith form diag(1,..,1,D). [Lean (theorem_20_1_linear_balance)] Project: RELATED: det = +-D in n-e72fb1d37d (23 Dec, later); same as classical circulant determinant.
- 20.2-20.3 mod-p phase laws; ABC-conditional separation. [Lean] Project: NOT IN PROJECT.

### Doc 21 (12-09) Double-step tower, m<=93
- 21.2 claims no m-cycles for m<=93 (stated as a new record). [Lean, verification floor 2^71 and LMN assumed; not checked by us] Project: NOT IN PROJECT as a claim; project records Gu's m>=170 proof (n-046244d718, n-c0d5ae7dcb), so it would not be a record if Gu stands.

### Doc 22 (12-09) 2-IET rigidity and near-Christoffel cycles
- 22.1 every nontrivial cycle has an odd element >= 2*tmin+3 (no Baker, no verification). [Lean (theorem_22_1_sharp_dynamic_range_2tMin_plus_3)] Project: RELATED (same phenomenon, theirs earlier): project SturmianPacking excludes odd ratio < 2(1-1e-20) (n-faa22b4d42, 15 Dec), gap closed n-44551b9d11 (17 Dec); later project bands go further (ratio < ~6, n-1aeb0e7e01).
- 22.3 no cycle one swap from Christoffel; no cycle localised near Christoffel below ~2e9 steps. [Lean, LMN / Barina assumed] Project: NOT IN PROJECT (note search).

### Doc 23 (12-09) Factor complexity and delocalisation of cycles
- 23.1 collision identity; low complexity at one large length forces a Diophantine inequality, slope ln3/ln(3/2). [Lean (theorem_23_1_binary_collision_identity)] Project: SAME core as n-d0ae4bd635 (theirs earlier; see COMPARE.md); identity classical.
- 23.2-23.3 far from every Christoffel rotation; scattered defects need Omega(sqrt K). [Lean] Project: Cousin of n-d0ae4bd635 Cor. 5.
- 23.4 xmax > 2tmin+8e6 (floor 2^68 + LMN). [Lean] Project: later project bands stronger.
- 23.5 determinants and coprimality for rotated Christoffel words. [Lean] Project: NOT IN PROJECT.

### Doc 24 (12-09) Height-slice complexity and uncertainty principle
- 24.1 either the cycle stays below 2^H(tmin+1) or more than (306/113)H elements do, so p(L) >= S or > (306/113)H. [Lean (theorem_24_1_unconditional_height_slice_complexity)] Project: SAME as n-d0ae4bd635 Theorem 2 (23 Dec); theirs earlier.
- 24.2 V separate excursions multiply the slope by V. [Lean (theorem_24_2_unconditional_multi_valley_amplification)] Project: NOT IN PROJECT.
- 24.3 complexity-discrepancy trade-off. [Lean] Project: Cousin of n-d0ae4bd635 Theorem 4.
- 24.4 complexity in the unbounded Syracuse alphabet. [Lean] Project: NOT IN PROJECT.

### Doc 25 (12-10) (p,q) analogues
- 25.1-25.2 determinants and gcd laws for (p,q) Christoffel numerators; no Christoffel solutions for (2,q), q = 1 mod 4. [Lean (theorem_25_2_universal_pq_christoffel_gcd)] Project: NOT IN PROJECT.
- 25.4-25.5 (p,q) window non-vanishing and collision identity. [Lean] Project: NOT IN PROJECT.

### Doc 26 (12-10) Divergent complexity, moments
- 26.1-26.2 eventually periodic itinerary forces a cycle; divergent orbit has p(L) >= 1.70L - C. [Lean (theorem_26_2_collatz_divergent_complexity_17_10)] Project: known: Dubickas 2009 Thm 5 (slope 1.70951, earlier than both); project notes n-e0723edbad (18 Dec, superlinear, stronger) and n-b75e75f3f5 (23 Dec) are later.
- 26.3 return-defect identity; 26.4 moment and mass-concentration identities for cycles. [Lean] Project: 26.3 classical; 26.4 NOT IN PROJECT (elementary).

### Doc 27 (12-10) Growth-complexity tradeoff, mod-12 laws
- 27.1-27.2 orbit maximum versus complexity; injectivity of parity words. [Lean] Project: classical (Terras) core.
- 27.3-27.4 mod-3 parity bijection; high-altitude inequality. [Lean] Project: classical / NOT IN PROJECT.

### Doc 28 (12-10) Fast-growing divergent orbits
- 28.1-28.4 odd-run ceiling, floor-bounded growth, no divergent orbit with at most one even step per window. [Lean (theorem_28_4_no_uniform_one_even_step_divergent_orbit)] Project: NOT IN PROJECT as stated; elementary.

### Doc 29 (12-10) Entropy-contraction duality
- 29.1 very high complexity forces low-weight windows, hence strict descent above a floor. [Lean (theorem_29_1_entropy_contraction_duality)] Project: NOT IN PROJECT (counting is Terras-type).
- 29.2-29.4 right-special factor rigidity. [Lean] Project: NOT IN PROJECT.

### Doc 30 (12-10) Entropy ceiling and reverse tree
- 30.3-30.4 odd preimage tree and 4x+1 coalescence. [Lean] Project: classical.

### Doc 31 (12-10) Stirling-Chernoff multiplicity
- 31.2 strict descent threshold at entropy H2(log_3 2). [Lean (theorem_31_2_sharp_h2_descent_threshold_and_multiplicity)] Project: NOT IN PROJECT; constant is the classical Terras entropy.

### Doc 32 (12-10) Affine drift, density, peak mod 12
- 32.1 bounds on the affine term; 32.2 2-adic density; 32.3 mod-9 period of 4x+1 rays; 32.4 peak/valley residues. [Lean] Project: classical.

### Doc 33 (12-10) Ascent chains and tail-minimum sieve
- 33.2 cycle max = 5 mod 12, min = 7 or 11 mod 12; 33.4 tail minima lie in {7,15,27,31} mod 32. [Lean (theorem_33_4_tail_minimum_and_cycle_min_mod32_mod96_sieve)] Project: classical sieve.

### Doc 34 (12-10) 2-adic isometry and cross-field remarks
- 34.1 parity prefixes determine residues; 34.2 D divides every rotation's drift; 34.3 height ceiling. [Lean] Project: classical.

### Doc 35 (12-10) Constructive closure and Kraft tree
- 35.3-35.4 stopping times for 28/32 residues mod 32; density-one tree. [Lean] Project: classical.

### Doc 36 (12-10) Affine sieve, mod 1024
- 36.2-36.4 kernel sieve removes 93.75% mod 1024; verified 1..1023. [Lean] Project: classical.

### Doc 37 (12-10) Survival curve and measure-zero barrier
- 37.1-37.4 monotone staircase of surviving classes; density arguments alone cannot close. [Lean; 37.4 informal barrier] Project: classical.

### Doc 38 (12-10) Slice-discrepancy equivalence, mod 65536 sieve
- 38.2 Collatz is equivalent to a finite stopping depth on every B-bit slice; 38.4 sieve to 65536. [Lean (theorem_38_2_archimedean_slice_discrepancy_equivalence)] Project: classical.

