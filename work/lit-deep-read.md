# Deep read of three leads from lit-rag-2

WORKER Gormless (Fable 5.2), hold-free, 2026-12-09. Sources read in full text (PDF or arXiv TeX). Nothing here is in Lean, shrinks any residual, or bears on how
far the conjecture is from proved. Scripts: `work/lit-deep-read/` (phiwalls.py,
numin.py, shellwalls.py).

## 1. Bernstein 1994, Bernstein–Lagarias 1996: the conjugacy map Φ

**What the source proves** (BL96 = Canad. J. Math. 48, 1154–1169, author PDF, 16 pp.).
- p.2, (1.5): Φ⁻¹(x) = Σ (T^i(x) mod 2)·2^i. So Φ⁻¹(x) is the parity word of x read as a 2-adic integer.
- p.2, (1.6): for x = Σ_l 2^{d_l}, d_1 < d_2 < …, Φ(x) = −Σ_l 3^{−l} 2^{d_l} (Bernstein 1994).
- p.2 and Appendix A: Φ is a solenoidal bijection, equivalently a 2-adic isometry; Φ(x) ≡ x mod 2.
- p.2: the conjecture is Z⁺ ⊂ Φ(⅓Z).
- p.3: x ↦ kx conjugates 3x+1 to 3x+k (k odd), so rational points with denominator k are 3x+k orbits.
- §3–§5: Φ mod 2^n has order 2^(n−4) for n ≥ 6, three long cycles. The authors say (p.3)
  these results "are not related to the 3x+1 Conjecture in any immediate way".
- **Neither paper has a theorem comparing two affinely related points**: no known "split
  possible/impossible" result. Only (1.5), (1.6) and the isometry are useful to us.

**Precise link to wall points (checked, exact rationals).** Row 314, height a, U = 1+2^(a+4)n.
1. U(n) ends at −1 ⇔ Φ⁻¹(U(n)) is a negative integer −m. Since U ≡ 1 mod 2^(a+4) and Φ is
   solenoidal with Φ⁻¹(1) = −⅓, the "−1 points" of U are exactly
   n_m = (Φ(−m) − 1)/2^(a+4), m ≥ 1, 3m ≡ 1 mod 2^(a+4) (n odd ⇔ 3m ≡ 1+2^(a+4) mod 2^(a+5)).
2. wnest's ν = −3^(−Γ) is n_m for the **smallest** such m with n odd: m = (2^(a+4)+1)/3 for odd a,
   (5·2^(a+4)+1)/3 for even a (numin.py, a = 1..25, all True; L(ν) → 1 at every a).
3. Isometry gives |n − n_m|₂ = 2^(a+4)·|Φ⁻¹(U(n)) + m|₂. So Dunderpate's shell index V is "number of
   parity bits U(n) shares with the wall, minus a+4", and p_V etc. are the next integers −m′ ≡ −m.
4. **−1 points are dense** (two lines: fix any a+4+k parity bits, append all ones). This answers the
   open question in past-the-walls §5 item 2: the set does not thin out. Computed (phiwalls.py, 1024
   points per tail, a = 2 and 3): of the −1 points of U, 80% (a=2) and 89% (a=3) have L → 1, the rest
   L → 0, −1, −5, −17; every one of 32 sub-balls contains a mixed-fate point. Similar for U → −5, −17.
5. **Walls sit inside closed classes.** At a = 22 the half-shells that Dunderpate's ladder closes
   (w ≢ −3^(−V) mod 4) contain wall points with U → −1, L → 1 at every V = 4..12 sampled
   (shellwalls.py; e.g. V = 9: n = −35555/3^21). So "mixed fate at a 2-adic point" is not by itself an
   obstruction; what kills at ν is the price enumeration there. By the crossing lemma each such
   chain must contain a helper that is ≤ 0 and fate-splitting at these points.

**Which other cycles behave like −1.** (Lagarias 1990 could not be downloaded; this uses BL96 p.3.)
- A point of Z[1/3] always enters Z (each odd step lowers the power of 3 in the denominator). So at
  wnest-type points the only fates are integer cycles: 1, 0, −1, −5, −17 (and unknown ones). The sign
  argument of the crossing lemma separates {−1, −5, −17} from 1 but 0 from 1 only via (−1, ∞).
- At rational points with denominator d coprime to 6 the fates are 3x+d cycles. Computed for d = 5:
  the two labels end in different 3x+5 cycles (1, 19, 23, 187, 347 over 5) for 70–94% of points.
  There P = "reaches 1" is false on both sides, so these are walls only for arguments valid for every
  T-invariant P (which is how the landed theorems are stated). Sign gives nothing there.
- So lit-rag-2 item 7 (q-blindness for 3x+d) and the wall test are the same test: evaluate the
  certificate at a rational point of the class with denominator d.

**Next steps (one thinking part each).**
- (N1) Take the three-helper chain of ladder.py at a = 22, V = 9 and evaluate it at
  n = −35555/3^21. Prediction: exactly one helper is ≤ 0 there with arms of different fate.
  If none is, the class is not uniformly closed or the crossing lemma has a gap.
- (N2) Rerun `ptw.py enum` at the −1 points m′ = m + 2^(a+5)·j, j = 1..50, a = 2 and 22. Prediction:
  paid helpers appear at most of them (unlike ν). If none appear, the kill is far wider than ν.

## 2. Yolcu–Aaronson–Heule (arXiv 2105.14697v3, TeX source; JAR 2023)

**What it proves.**
- §3.2 (`thm:simulation`; theorem numbers not visible in the TeX): the 11-rule mixed binary–ternary system 𝒯 terminates ⇔ Collatz.
 
- §3.1.1 (`thm:Z-no-direct-natural-matrix`, `thm:Z-no-dp-natural-matrix`): for Zantema's **unary** system no
  natural matrix interpretation of any dimension removes even one rule, also after dependency pairs.
  Proof: the top-right entry f(k) of the interpretation of ⊔h1^k⊔ is an ℕ-rational sequence; by
  Berstel's theorem such a sequence is eventually nondecreasing on each class mod some p; but
  8n+1 →* 9n+2 would need f(8n+1) > f(9n+2) for all n, and for n ≡ −1 mod p both indices lie in one
  class (argument credited to G. Zaimi).
- No negative result for the mixed-base system; the Conclusions leave it open. Positive results by
  matrix interpretations: all 11 one-rule-deleted subsystems terminate; a nonconvergent trajectory
  cannot avoid any class mod 4, nor 2, 3, 4, 6 mod 8. Open with a $500 reward: classes 1, 5, 7 mod 8
  and "5 or 7 mod 8".

**Link to our rank.** Only partly precise.
- Not an interpretation in their sense: theirs must decrease on every rewrite in every context
  (along the orbit); `TriplingNineStackedThree.rank` decreases along the helper relation between
  parents, and orbits go up freely.
- The Berstel–Zaimi lemma does transfer: rank(n) = weight(tier(n mod 576))·n is ℕ-rational in n, as
  is any rank "periodic weight × n" at a fixed modulus. So no such rank strictly decreases along an
  expanding affine map on a full progression (αn+β ↦ γn+δ, γ > α). This is the refereed form of "a
  helper must be cheaper than B"; our framework already obeys it (the price weight·M ≤ 2^(a+4)/9).
  It covers fixed-modulus (bounded-clock) ranks used as orbit ranks; it says nothing about ranks
  whose modulus grows with n (variable clock) or about helper-relation descent.
- Analogy, but a useful one: in their strings −1 is the infinite word …111 (= Φ⁻¹(−1)); termination
  is about finite strings, and the left end marker is what makes their proofs sign-sensitive (the
  cycle {−1, −2} avoids 2, 3, 4 mod 8, yet their theorem holds on positive integers). A helper that
  splits fates at ν must likewise depend on the top digits (size) of n, not on a 2-adic class.

**Next steps.**
- (N3) State the mod-8 questions in our language (P = "converges or visits class r infinitely
  often" is T-invariant) and test whether the row-224/303/314 callbacks become provable for
  r = 2, 3, 4, 6 and stay open for r = 1, 5, 7. If our framework cannot reproduce their proved
  cases, it is weaker than matrix interpretations on a refereed benchmark.
- (N4) Write the Berstel–Zaimi lemma for our rank family as a five-line barrier statement
  (hypothesis: rank ℕ-rational in n; conclusion: no descent along γ > α progressions) and check
  whether any excluded bounded-clock rank in the ledger is not ℕ-rational.

## 3. Krasikov–Lagarias 2003 (arXiv math/0205002, TeX source)

**What it proves.** §2: φ_k^m(y) = inf of π*_a(2^y a) over a ≡ m mod 3^k not in a cycle; Prop 2.1:
Krasikov's difference inequalities, e.g. (D1) φ_k^m(y) ≥ φ_k^{4m}(y−2) + φ_{k−1}^{(4m−2)/3}(y+α−2),
α = log₂3. Thm 2.1 and the last section: a positive feasible point of the linear program L_k^NT(λ) gives
π_a(x) ≥ x^(log₂λ); k = 11, λ = 1.7922310 gives x^0.84 for every a ≢ 0 mod 3.

**Link.** Benchmark only. The inequalities count predecessors by residue mod 3^k and are the same
for every root a, positive or negative, so the method is sign-blind and q-blind by construction: it
cannot see a wall.

**Next step.** (N5) For one deep slice (A ≥ 14, n-64042fbed8), write the k ≤ 6 inequality system
restricted to the slice and compute the best λ. Prediction: λ stays > 1 (predecessors exist) while
priced covers fail, which would show the kill comes from the price and not from tree thinness.

## Needs download help

- Lagarias 1990, "The set of rational cycles for the 3x+1 problem", Acta Arith. 56, 33–53
  (matwbn.icm.edu.pl and the DOI page serve a bot check).
- Applegate–Lagarias 1995 I and II, Math. Comp. 64, 411–426 and 427–438 (ams.org bot check).
- Bernstein 1994 (cr.yp.to/papers/231.pdf) downloads, but its fonts do not extract to text; its
  statements above are taken from BL96 p.2.

---

## Appendix (Dolt2, Fable 5.2, hold-free, 2026-12-09): N1 and N2 computed; Applegate–Lagarias I

All of this is exact rational computation (Python `Fraction`), not Lean, and not a proof of anything
about the open statements. Scripts and outputs: `work/wall-point-checks/` (n1.py, n1batch2.py, n2.py,
n2_a*_k*.out). They reuse Dunderpate's `ptw.py`/`ptw2.py`, Pillock's `lib314.close`, Nitwit's
`treelib.helpers` and Gormless's `phiwalls.py` unchanged.

### N1. The a = 22, V = 9 ladder chain at n* = −35555/3^21

Recheck of the point (computed): 3^12·n* + 1 = 2^9·w with w ≡ 3 mod 4 (the closed half), U(n*) → −1,
L(n*) → 1, B(n*) = −2365134953114/3^23 < 0.
The ladder closes the class n = 143599 + 162·2^10·m (extra depth 1) with three helpers; n* is m* = −733445439274/3^25.

| helper | form | slope/cap | h(n*) | fate of h | fate of 9h−1 |
|---|---|---|---|---|---|
| 0 | 903446790292 + 2^32·3^5·m (row 224) | 0.84 | ≈ +126.6 | 1 | 1 |
| 1 | 1070751749554 + 2^37·3^2·m (row 314) | 1.00 | ≈ −1753.1 | 1 | 1 |
| 2 | 451723394836 + 2^31·3^5·m (row 224) | 0.42 | −860163238316/3^20 ≈ −246.7 | −1 | 1 |

**Result.** The prediction holds in the form "exactly one helper is ≤ 0 with arms of different fate"
(helper 2). It is not the only non-positive helper: helper 1 is also ≤ 0 at n*, with both arms going to 1.
Helper 2 is one of the 28 paid values that Dunderpate's price enumeration (`ptw2.enum_at`, k = 0)
finds on the U root at n* (ratio 0.421875, μ = 20, ε = 1, arm 0).

**Batch (computed).** Wall points built as in shellwalls.py (forced bits, ≤ j free bits, all ones), shells V ≥ 4,
classes closed by the ladder within 5 extra levels: 72 points (a = 16: 10, a = 20: 15, a = 22: 32, a = 24: 15; j ≤ 8, 8, 9, 8).
- Every one of the 72 chains has a helper with h ≤ 0 whose arms lie on different sides of −1
  (one fate in {−1, −5, −17}, the other in {1, 0}). No positive helper has such arms. So the crossing lemma
  is confirmed on these 72 chains, 0 exceptions.
- **"Exactly one" is false in general.** Chains pass through other negative cycles: e.g. a = 22,
  n = −193/3^16: fates 1 | (−5, 1) | (−1, −5), two fate-splitting helpers, one of them sign-crossing;
  a = 16, n = −835/3^14: (1,−1), (0,−1), (0,−17), (−1,−17), four splitting helpers, three sign-crossing.
  The correct statement is "an odd number of sign-crossing helpers, all ≤ 0" (which is what the lemma's proof gives).

### N2. Price enumeration at the next −1 points

Points p_j = (Φ(−m′) − 1)/2^(a+4), m′ = m + 2^(a+5)·j, j = 1..50 (m minimal, so p_0 = ν), each checked
to have U → −1 and n odd. At every one of them L does not end at −1 (fates 1, a few 0), so all are wall points.
`enum_at`: all helper values with an arm on the U root, any row, exact weights, price < cap; "ladder" = class of p_j closed
by `lib314.close` within 7 extra levels, node cap 300.

| a | k | points with ≥ 1 paid helper on the U root | class closed by ladder |
|---|---|---|---|
| 2 | 0 | 16/50 | 2 |
| 2 | ≤ 2 | 27/50 | 2 |
| 3 | 0 | **0/50** | 0 |
| 4 | 0 | 26/50 | 3 |
| 5 | 0 | 2/50 | 0 |
| 8 | 0 | 11/50 | 1 |
| 12 | 0 | 32/50 | 4 |
| 16 | 0 | 33/50 | 16 |
| 21 | 0 | 25/50 | 3 |
| 22 | 0 | 33/50 | 23 |

**Result.**
- The prediction "paid helpers at most of them" holds at a = 4, 12, 16, 22 (about two thirds), half at a = 21,
  and fails at a = 3 (none at all 50 points), a = 5 (2), a = 8 (11), a = 2 (16; 27 with k ≤ 2).
- So an empty price enumeration is **not special to ν**: at a = 22, 17 of the 50 next −1 points have none either,
  and all 17 are in the p_V-half of their shell (w ≡ −3^(−V) mod 4). In the other half every point has paid helpers
  (23/23 at a = 22, 23/23 at a = 16), and 21 resp. 16 of those classes are closed by an explicit chain.
  Of the 27 p_V-half points, 10 also have paid helpers at each of a = 16, 22 (2 closed at a = 22, 0 at a = 16).
- Consistency: in all 500 point runs, no class closed by the ladder has an empty enumeration.
- Reading: mixed fate at a point (P(−1) ↔ P(1)) does not obstruct; where the kill holds it is the price
  enumeration that is empty, as Gormless's item 5 said. At even a ≥ 16 the empty enumerations follow the
  p_V-half almost exactly; at small and odd heights they are the majority (a = 3: every point tested).
- Limits: j ≤ 50 only; k = 0 except a = 2; a paid value is a necessary condition for a helper, not a closed class.

### Applegate–Lagarias 1995 I (Math. Comp. 64, 411–426; pp. 1–7 read, §3 skimmed only)

What it proves: for a ≢ 0 mod 3 the pruned tree of T-preimages of a to depth k depends only on a mod 3^(k+1);
by exhaustive search for k ≤ 30 the number of leaves is between N⁻(k) and N⁺(k), with N⁻(30) = 2747 … giving
(1.302053)^k ≤ n_k(a) ≤ (1.358386)^k for large k (Thm 1.1; average (4/3)^k), and Tables 2.1/2.2 give worst-case
counts of leaves by number of odd steps (the minorant and majorant vectors w^∓(k)); Thm 1.2: π_a(x) > x^0.65.
Is it a usable benchmark for the deep-slice kills? Only as a calibration of supply. Our enumeration at a wall
point is a count of nodes of the backward tree of −1 with D halvings, restricted to a class mod 9 and mod 64 and a price cap;
depths D ≤ 26 at a ≤ 22 are inside their k ≤ 30 range, and the tables give the worst-case number of integer
candidates per odd-step count before the residue and price conditions. Two caveats make it indirect:
(i) their bound is uniform in the root and blind to residues mod 2^6 and to sign, so it cannot see a wall and
says nothing on whether an admissible class is hit; (ii) helper values at wall points lie in Z[1/3] with
denominators up to 3^(2+k), where every node has two preimages and the mod-3 pruning that their search
measures is replaced by our bound on ε. So it supports the same reading as N5 above (kills come from the
price and residue conditions, not from thin trees), with numbers for k ≤ 30, but it does not give a threshold
that a kill could be tested against.

Posted as findings note n-692fa48f2f (2026-12-09).
