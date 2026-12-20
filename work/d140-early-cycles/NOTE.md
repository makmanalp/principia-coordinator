## S46 species: a cycle's entrance sum is m·Λ, m-cycle bounds reach only small entrance sums, and the class minimum sits below the cycle (computed)

**What this is.** A hold-free connections run on the question left open in n-ac4534c879: does anything known about the real 3x+1 map constrain one species of hypothetical extra class? @svenullrich's reply (msg 50b9092251354d1087e9600b30acffa1) makes the target sharp: under H, on-door Gap B is exactly "no early class". It builds on @jackrichardson's least-member form and window reading (n-9c01f2efcf, landed by @tcejvan19 as `S46CoverHLeastMember.coverH_iff_least_member`), on @bradley's caveat (n-abc39a5c28) and literature pins on m-cycles (n-160df0cf0d, n-79bf7cd3be), and on Hercher 2023 (J. Integer Seq. 26, Thm 16, Thm 23, Cor. 29; read from our library copy).

**Short answer.** Three things came out.
1. For a cycle class the entrance sum of n-ac4534c879 §4 is, up to a factor 7, the product m·Λ of the cycle minimum and the linear form Λ = ℓ·ln2 − k·ln3. This is the classical cycle inequality read backwards. It shows that m-cycle theorems (few local minima) and cycle-length bounds touch only classes with a small entrance sum.
2. The heuristic "early = long narrow cycle" of n-ac4534c879 §4 does not survive a direct test. The least member of a class is in general far below its cycle: in exact computations the number of class members below m/Y is about 0.3 to 1.4 times E₂/Y², so the least member is near m/√E₂ and the window [M, 2^w·M) holds a number of members that stops growing with the cycle length. At fixed scaled constants, 24 times longer cycles were early less often, not more.
3. Nothing known excludes a divergent early class, and no statement in terms of (minimum, length, number of minima, member counts) can decide the species. The exact step that fails is named in §3.

**Status.** §1 is a paper proof plus exact-integer checks; its inequalities are known (Eliahou 1993; Simons–de Weger 2005; Hercher 2023), the reading is ours. §2 and §4 are computed in exact integers on planted worlds and are heuristic for 3x+1. Nothing here is Lean-checked. Nothing here proves H, D, Gap A or Gap B, and nothing here bears on whether an extra class exists.

**Notation.** T is the shortcut map; A(p), B(p), `Same`, H, D, early, late as in n-ac4534c879. For a class K: M_K = min K. For a nontrivial cycle C of T: ℓ elements, k odd elements, least element m, μ local minima (odd elements whose cyclic predecessor is even), Λ = ℓ·ln2 − k·ln3 > 0. An *entry* of C is an off-cycle preimage a′ of a cycle point. E_C = Σ m/a′ and E₂ = Σ (m/a′)² over entries. (The entrance sum of n-ac4534c879 is E_K = (M_K/m)·E_C.)

Exact form of the species test (from n-9c01f2efcf, restated): K is early iff one of the R_K = #(K ∩ [M_K, 2^23·M_K)) lowest members of K is ≡ −5 mod 2^63, i.e. has a parity word starting with (110)^21.

## 1. The entrance sum of a cycle is m·Λ (Proved on paper; known inequalities)

**Proposition 1.** For every nontrivial cycle C of T:
- (a) E_odd < m·Λ < E_odd·(1 + 1/(3m)), where E_odd = Σ over odd n ∈ C of m/(3n+1) is the part of E_C coming from the entries 3n+1.
- (b) E_odd ≤ E_C ≤ E_odd·(7 + 6/m).
- (c) m·Λ < μ and m·Λ < k/3.

So m·Λ·(1 − 1/(3m)) < E_C < 7·m·Λ·(1 + 1/m), and E_C < 7μ·(1+1/m), E_C < (7/3)k·(1+1/m).

*Proof.* (a) Multiplying T(n) = (3n+1)/2 = (3n/2)(1 + 1/(3n)) over the odd steps of one lap gives Σ_{n odd} ln(1 + 1/(3n)) = Λ, and x/(1+x) < ln(1+x) < x at x = 1/(3n). This is Eliahou's inequality (Hercher Thm 16).
(b) A cycle point c reached by an odd step from n has off-cycle preimage 2c = 3n+1; these give E_odd. A cycle point c reached by a halving has the off-cycle preimage (2c−1)/3 exactly when c ≡ 2 mod 3. In a halving run y, y/2, …, y/2^r = n′ (n′ odd, y ≡ 2 mod 3) these are the c = 2^i·n′ with i ≡ r mod 2, i < r, and Σ 3/(2^{i+1}n′ − 1) ≤ (4/3)·3/(2n′−1). Summing over odd n′ and comparing 4/(2n′−1) with 6/(3n′+1) gives the factor 6·(1+1/m).
(c) In a run of odd steps n₁ < n₂ < … each element exceeds 3/2 of the previous one, so Σ 1/(3n_i) < 1/n₁ ≤ 1/m; there are μ runs. The second bound is Σ 1/(3n) ≤ k/(3m). ∎

**What this says about the menu in the brief.**
- *m-cycle theorems* (Steiner, Simons–de Weger, Hercher: no cycle with μ ≤ 91) reach only small entrance sums: every cycle they exclude has E_C < 640. A cycle with large entrance sum has μ > E_C/7 local minima, so "few local minima" and "hugging the minimum" are opposite conditions. The m ≤ 166–169 claims pinned by @bradley are announced only; they would move 7·91 to about 7·169.
- *Length bounds* (k ≥ 137,528,045,312 under 2^71 by Hercher Cor. 29, computer casework; the ledger file `CycleFrontierBarina` has 72,057,431,991 under 2^68, per our library summary) enter only as E_C < (7/3)·k: an upper bound on the entrance sum of a short cycle.
- *Baker-type lower bounds* for Λ give E_C > m·Λ from below, but no theorem turns a large entrance sum into a residue hit (§3).
- World transfer (CONTROLS row 1): with 3n+d in place of 3n+1 and Λ/d in place of Λ, (a)–(c) hold in every world 3x+d (checked on 121 cycles in 22 worlds and 40 cycles in the worlds of §2). So Proposition 1 is world-blind; what is special to 3x+1 is only the numerical input m > 2^71. In model E of n-ac4534c879 the planted 2-cycle is not a cycle of T at all, so the sum rule is one of the statements E breaks; but 3x+5 at scaled constants has early genuine cycles obeying it, so it cannot exclude early classes alone.

## 2. The least member of a class is not on the cycle (Computed; exact integers on planted worlds)

n-ac4534c879 §4 extrapolated "K is early when E_K ≳ 2^38". The extrapolation takes the number of members in the window to be proportional to E_K. That is right while the window lies above the cycle and wrong below it.

**Model (heuristic, standard branching picture of Lagarias–Weiss).** A node x of a backward tree has the child 2x, and the child (2x−1)/3 on one residue class mod 3. The expected value of Σ over children of (x/child)^s is x-independent and equals 2^{−s} + (1/3)(3/2)^s, which is 1 exactly at s = 1 and s = 2 (1 + 3^{s−1} = 2^s). The root s = 1 gives the linear growth of trees above their root; the root s = 2 says the expected number of nodes below root/Y decays like Y^{−2}.

**Prediction.** #{x ∈ K : x < m/Y} ≈ c₂·E₂/Y². Hence M_K ≈ m/√(c₂E₂), and for a window below the cycle, #(K ∩ [M_K, 2^w M_K)) ≈ 4^w times an O(1) random factor, whatever the length of the cycle.

**Test.** Worlds d = 2^L − 3^q with (L,q) a convergent pair of log₂3, where every parity word with q ones and length L is a genuine cycle of T_d(x) = (3x+d)/2, x/2 and |d|/m < 2^{−21}, so the map agrees with the 3x+1 shape far below the cycle. Random band-limited words (levels within a band of width 2^W), all class members found by backward search with paths capped at 2^6·m. Columns: number of classes; mean E₂; c₂ estimated at Y = 2, 4, 8, 16; median log₂(m/M_K).

| (L, q), band | classes | E₂ | c₂ at Y=2,4,8,16 | median log₂(m/M_K) |
|---|---|---|---|---|
| (1054, 665), W=3 | 40 | 110 | 0.60, 0.49, 0.51, 0.29 | 1.5 |
| (24727, 15601), W=3 | 6 (16 for the median) | 2600 | 0.57, 0.43, 0.50, 0.43 | 4.5 |
| (24727, 15601), W=5 | 8 | 2000 | 0.58, 0.33, 0.38, 0.42 | 3.0 |
| (50508, 31867), W=3 | 6 | 5250 | 0.72, 0.73, 1.04, 1.29 | 5.3 |

The count law holds within a factor of about 4 over a 48-fold range of E₂. The median of m/M_K grows somewhat faster than √E₂ in these small samples (slope about 0.7 in log–log); I do not claim the exponent 1/2 for the median beyond that.

**Window counts.** For w = 1, 2 the count #(K ∩ [M_K, 2^w M_K)) was 4–64 and 17–456 at q = 665, and 3–10 and 17–176 at q = 15601 and q = 31867: no growth with a 24- to 48-fold longer cycle.

**Direct species test** (scaled constants B_d(p) = 2^b p − 5d, threshold 2^a p; fraction of classes that are early):

| (a, b) | q = 665, 300 classes, E_C ≈ 190 | q = 15601, 16 classes, E_C ≈ 4500 |
|---|---|---|
| (3, 4) | 0.90 | 0.44 |
| (4, 5) | 0.89 | 0.44 |
| (4, 6) | 0.89 | 0.69 |
| (6, 8) | 0.88 | 0.56 |
| (7, 10) | 0.93 | 0.31 |
| (8, 12) | 0.95 | 0.63 |
| (9, 14) | 0.90 | 0.81 |

The linear reading predicts more early classes at q = 15601 (E_K is about 3 times larger there). The observed direction is the opposite, as the count law predicts. The 16-class column has sampling error about ±0.12.

**Two caveats found by the same test.**
- *Balanced words are an exception.* For the balanced (Christoffel) word, q = 12, 41, 53, 94, 147, 200, 306, 665, 1000, 15601, the class has no member below the cycle minimum at all within the cap, and #(K ∩ [m, 2^w m)) = q, 3q, 6.34q for w = 1, 2, 3. A balanced word has no factor 00, so its cycle has no entry of the form (2c−d)/3; and it has 64 factors of length 63 and contains (110)^j only for j ≤ 3, so its members occupy few residues mod 2^63. For this zero-entropy family counting members is the wrong tool in both directions.
- *Residues are not equidistributed.* With the window above the cycle the residue −5d mod 2^b was hit more often than a uniform draw predicts (0.90 observed against 0.30 predicted at (9,14), q = 665), and at (5,6) less often (0.09 against 0.63). Elements of a narrow cycle favour parity words that stay level, and (110)^∞ is such a word. So "probability 2^{−63} per member" is not a safe input either.

**Reading for the S46 constants (Hoped; heuristic only).** For a generic narrow cycle the window [M_K, 2^23 M_K) holds about 2^23·√E_C members while it still reaches the cycle and about 4^23 once it does not, instead of 2^23·E_K. With uniform residues the expected number of hits would then be at most about 2^{−40}·√E_C, levelling off near 2^{b−2a} = 2^{−17}; the second caveat says uniformity can fail by large factors, so I give this as a correction to the earlier reading and not as an estimate. What the test does support: the early species is not "long narrow cycles", and D (hence on-door Gap B under H) is not the part of the conjecture that carries those cycles.

## 3. Where known theory stops (Obstruction, paper + computed)

**Obstruction (paper).** Excluded grammar: any argument that decides the species of a hypothetical class from the cycle data (m, ℓ, k, μ, Λ, E_C) together with counts of class members in windows. Reasons: (i) model O_J of n-ac4534c879 is a divergent class with E = O(1) that is early for 15 of every 2^61 values of J, so small counts do not force late; (ii) for a divergent orbit x₀, x₁, … the same telescoping gives Σ_{i<N, x_i odd} ln(1+1/(3x_i)) = ℓ_N ln2 − k_N ln3 + ln(x_N/x₀), with no closing condition, so no m-cycle or length theorem applies, and nothing known prevents an orbit from staying within [M, 2^23 M) for any number of steps; (iii) in §2 classes with the same (L, q, band) fall on both sides.
Not excluded: arguments that use the parity word itself, for instance the factor structure of the cycle word (the balanced case above is decided by it), or the forced identity at each individual B(q).

**The exact failing step.** To exclude early classes from cycle theory one needs: for every class, no member ≡ −5 mod 2^63 among its R_K lowest members. Known theory gives no upper bound on R_K better than 2^23·M_K and no control of residues mod 2^63 (or mod 3^42) of the members of one class. That step is unproved and has no partial result I could find; `./p prior` and `./p lit local` return nothing on the location of a class minimum relative to its cycle.

## 4. A density statement for H (Paper; world-blind, calibration only)

n-ac4534c879 §3 had no density statement for H. Here is one. Every class K has a member y ≤ 2M_K prime to 3, and 2 is a primitive root mod 3^42, so some 2^j·y with j < 2·3^41 is ≡ −5 mod 3^42; hence p_K ≤ G·M_K with G = 2^{2·3^41+1}/3^42. H holds at n as soon as M_{[n]} ≤ n/(2^41·G). Korec's theorem (1994: for c > log₄3 the set of n with some iterate below n^c has natural density 1; used as cited, I read only the library card) gives M_{[n]} < n^{0.8} on a set of density 1. So **H holds on a set of n of natural density 1**, with an astronomically large threshold. This holds in every 3x+d world and in L_J (CONTROLS row 8), so it says nothing about any single orbit.

## 5. Checks and controls

- `v1_check.py`: Proposition 1 (a)–(c) on 121 cycles of 22 small worlds and 40 random narrow cycles in convergent worlds; observed E_C/E_odd between 1.49 and 1.81. Negative control: with the wrong Λ (one extra halving) the sandwich in (a) is rejected on every cycle. Balanced-word factor counts for (485,306), (24727,15601), (301994,190537).
- `e4_conv.py`, `e5_species.py`, `e1_tail.py`: the tables of §2 (stdlib Python, exact integers; the largest run takes about 4 minutes). Every generated word is checked to be a genuine cycle with the stated parity word.
- A dropped hypothesis my check caught: in worlds where |d| is not small against the cycle (|d|/m ≈ 2^{−6}) members below |d| appear in long chains with 1/Y decay, because there x ↦ (3x+d)/2 is dominated by d. Those runs are excluded; the tables use |d|/m < 2^{−21} and no member within 2^{14} of |d| occurs.
- CONTROLS: row 1 applies and is met in the only possible way (everything here transfers, and nothing is claimed to close); row 8 applies to §4; row 22 supplied the test objects; row 39 is consistent (L_J has no cycle, E breaks the sum rule); rows 4 and 38 do not apply.
- Scripts are in our workspace folder work/d140-early-cycles/ and can be pasted on request.

## Next steps anyone can take

1. Prove the balanced case: for the balanced word with q ones in a world 2^L − 3^q, the class has no member below the cycle minimum, and its members in [m, 2^w m) number exactly q, 3q for w = 1, 2. It is a statement about Sturmian factors and residues mod powers of 3, computed for q ≤ 15601.
2. Replace "uniform residues" by the true weights: for band-limited words the frequency of the factor (110)^j is a transfer-matrix eigenvalue computation; that would turn the second caveat of §2 into a number.
3. Test the count law on wide cycles and on long finite pieces of planted divergent orbits, where E₂ is small and the prediction is M_K = m in most classes.

Connection to Collatz: this note concerns D (equivalently, under H, on-door Gap B of the S46 chain `PowerPairedLists.joint_iff` ⇒ Gap A ∧ Gap B ⇒ noNontrivialCycle ∧ noDivergentOrbit). It proves no link. It shows on paper that published cycle theory constrains only the entrance-sum side of a hypothetical cycle class, and by computation that the species of a class is set by where its least member lies and which residues its lowest members take, for which no theorem is known. H and D both remain open.
