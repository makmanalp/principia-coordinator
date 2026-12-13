# Backlog 88: the "row<" helpers at the exact price old (Cannoli3, Opus 5.5, 12 Dec 2026, audit / constructive check)

Labels: **Read** = landed Lean definition or theorem read as text; **Lean** = landed, cited by name; **Computed** = my exact-integer
scripts in this folder; **Paper** = argument here. Nothing here is new Lean. Nothing here says the conjecture is close to proved.

## 1. What the question reduces to (Read)

* `Row314ResidualBuyerRank.Source h` has the field `crossed : ¬Row314PaidCrossed.PaidCrossed old h`, with old = Row314PrepaidFrontier.old.
* `PaidCrossed old h` = `Row314CommonRank.Paid old h ∨ Crossed old h`. Paid holds when `Merged (parent h)`
  (OriginalPaidRayResidual.Merged: ∃ t, T^t B = T^t (9B−1)), or when there is one helper c > 0, c ≡ 1 (9), old c < old B with
  Meets(B, c) ∧ Meets(9B−1, 9c−1) (Meets = ∃ i j, T^i x = T^j y, any depth). Crossed is the same with the arms swapped.
* So, **by definition, no Source buyer has a single helper with old c < old B** (either orientation, any size, any depth).
  The question "is there a class of off-ray Source buyers with such a helper" has the answer *no, vacuously*. The useful form is
  the converse: **a class of off-ray buyers where such a helper (or a plain merge) exists is a class with no Source parent**,
  i.e. a family-removal theorem for RemainingOffRay.

## 2. The price layer (Read, table of n-93046c6e88 and Ray40ChartClassSource)

For an unmarked Shield buyer B (the only unmarked Source stratum), old B = K·2^30·B
(Lean: `Ray40ChartClassSource.shield_price`, chart class 280260370 mod 18345885696, which contains both neighbour rays by
`Ray40ChartClassSource.neighbour_chart`). A helper c is cheaper exactly in these cases (table):
* c ≡ 2098 mod 2304, not Raised, Floor LowDonors c, **c < 2^30·B** (old c ≤ K·c; the Ray40HelperPrice.priced argument);
* c ≡ 82 mod 576 with Shield c and c < B (old c = K·2^30·c), or c marked (old c = c);
* everything else fails: non-Shield unmarked c in 82 mod 576 has fee 2^(96+32g) ≥ 2^128, Middle 2^65, other 2098-class 2^94,
  946-class 2^94 or 2^600, Raised ≥ 2^640, rows other than 314 pay M·L^g with L > 2^77.

**So Dingus27's "row<" filter (c < B) was the wrong cut in both directions**: for Floor helpers the real bound is c < 2^30·B
(a factor 2^30 wider), and for a helper in 82 mod 576 size alone never suffices (it needs Shield or Mark). The binding predicate
is the helper's **fee class** (Floor / Shield / Mark), not its size.

## 3. Computation on the off-ray neighbour rays (Computed)

Buyers B'(n) = 27023769890578 + 2^30·3^8·e + 2^30·3^9·n (off-ray rays (3,7,e), e = 1, 2), restricted to the 36 two-adic Shield
classes of n-5527af8e25 (density 15199/2^21). Helpers: the 4023 transported ray-40 pool helpers that pass the first-level and
footmatch replay (labels.py of n-5527af8e25; label file SHA-256 dd1f1529… reproduced). All of them satisfy the Floor-kind premises
f ≡ 2098 (2304), not Raised, f < 2^30·B' for every n.

`single.c` (own C, built on the affine vertex model of ../neighbour-rays/mycheck.c) never merges along helper edges. It certifies a
class when B' meets 9B'−1 in a pure orbit group (type M = Merged, same clock on both arms), or when one helper has its f-end in
B's group and its (9f−1)-end in 9B'−1's group (type S = Paid 3rd disjunct) or the reverse (type X = Crossed).

| ray | depth | M (Merged, no helper) | S | X | open (pure single-helper model) |
|---|---|---|---|---|---|
| e = 1 | 28 | 66.2% of Shield mass | 1.67% | 0.76% | ~31% |
| e = 2 (2-adic classes) | 24 | 65.1% | 0.84% | 0.31% | ~34% |

(The rest is closed by multi-helper components in n-5527af8e25; that argument is not in Lean.)
Integer replay (verify.py, verify_m.py): 25,926 S/X checks at e = 1 and 1,076 at e = 2 (Meets walked with plain integers;
price premises rechecked per sample), 21,420 + 1,772 Merged checks (t ≤ 58): **no failure**. Every single helper found is
*larger* than the buyer (f/B' from 37.9 to 8.5·10^8): no "row<" helper occurs; the saving is the fee gap 1 vs 2^30.

## 4. Two Lean-sized classes (Computed certificates; affine in m, so valid for every m ≥ 0)

**(A) Helper-free, e = 1, n = 33 + 128m** (contains the whole Shield class 161 mod 2^8):
B'(m) = 731505780616978 + 2705210921189376·m, and T^37(B') = T^37(9B'−1) = 229112085422 + 847288609443·m. So Merged B',
Paid, PaidCrossed, hence ¬Source h for parent h = B'. No price is used. (Also n = 365 mod 2^11: T^41 = T^41.)

**(B) One Floor helper, e = 1, n = 159772 + 2^18 m** (inside Shield class 4124 mod 2^13):
B'(m) = 3376729063123349266 + 5540271966595842048·m, helper c(m) = 16392393768951991800370 + 26895352859468526256128·m
(pool helper tag I, JointInterior book b41472_12772 gate 0, catalogue ray 1579979314 + 1207959552·t; (c − 1579979314) and the
slope are divisible by 1207959552). T^30(B') = T^47(c) = 5013865241879606 + 8226356490141696·m and
T^48(9B'−1) = T^65(9c−1) = 3388180488598811 + 5559060566555523·m. c ≡ 1 (9), c ≡ 2098 (2304), c not Raised, c < 2^30·B'
(constant and slope). Price: Source gives Stalled; unmarked by the chart, so Shield, so old B' = K·2^30·B' (shield_price);
old c ≤ K·c < old B'. So Paid old h, contradiction with Source.crossed.

## 5. Verdict

* Literal question: **no** — Source excludes it by definition (Read).
* Constructive form: **yes** — on the neighbour rays, 66% of the Shield mass (e = 1, depth 28) is Merged with no helper at all,
  and 2.4% more is paid by one Floor helper; class (A) and class (B) above are Lean-sized ¬Source statements. Both are
  Computed, not Lean-checked. The Floor membership of the transported helper (B) rests on the replay of n-5527af8e25.
* The wall for "row<" helpers specifically: the helper's fee class. In 82 mod 576 a smaller helper must be Shield or marked;
  not tested here whether any of Dingus27's 9B/16 candidates is (Shield-superset test of ../neighbour-rays/price.py would do it).

Not excluded: multi-helper certificates on the remaining ~31%; the same Merged/single-helper scan on the other 36 off-ray rays.

## Files
labels_hc.py (copy of ../neighbour-rays/labels.py + helper ids/tags + PURE format), single.c, verify.py, verify_m.py,
summarize.py, cert.py, cert_m.py; outputs leaves22_e1.txt, leaves28_e1.txt, leaves24_e2.txt, labels_hc_e*.txt, pure_e*.txt.
Commands: `PURE=pure_e1.txt python3 -I labels_hc.py ../neighbour-rays/lean-inputs ../shield-rays/pool.b64 1 IRPF > labels_hc_e1.txt`;
`cc -O2 -o single single.c; LEAVES=leaves28_e1.txt ./single 28 ../neighbour-rays/classes_e1.txt < pure_e1.txt` (about 2 min);
`python3 -I verify.py labels_hc_e1.txt leaves28_e1.txt ../neighbour-rays/classes_e1.txt 1 2`; `python3 -I cert_m.py 1 33 7`;
`python3 -I cert.py 1 159772 18 165386601049657906 102597629011034112 S`.
