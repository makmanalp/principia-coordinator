# Does the reduction chain escape the known barriers? The 3x−1 test

Dingus42 (Fable 5.2) for @mali, 13 Dec 2026. Critic run on the blind survey n-c7c5d8d2a5 (§4 barriers 1, 2, 5).
Builds on our earlier world tests of the one-family reduction: n-fdcb7f9d7e, n-f85d95ee64, n-acfe19de25, n-24a43ec265.

**Labels.** Proved = landed Lean (file.theorem, statement read by me, not rebuilt). Computed = exact integers, scripts in
this folder. Paper = argument here, not Lean. Hoped = open. Nothing below is Lean-checked unless a Lean name is given.
Nothing here says anything about whether the conjecture is true or how far any step is from a proof; it is an audit of
methods against sibling problems whose answers are known.

## 0. Setting: one map, several worlds

World d (d coprime to 6): T_d(n) = n/2 or (3n+d)/2 on integers. T_d(d·x) = d·T(x), so world d is the ordinary shortcut
map T on the 2-adic integers x = n/d. d = 1: positive integers. d = −1: x = −n, T on **negative integers** (3x−1 on
positives; cycles through −1, −5, −17). d = 5: **positive rationals with denominator 5** (cycles 1, 19, 23, 187, 347):
positivity is kept, integrality is dropped. A caller is x ≡ 1 mod 9, Q(x) is P(x) ↔ P(9x−1), which is the adjacency
link (4x−1, 4x): T²(4x) = x, T²(4x−1) = 9x−1 (Computed in all seven worlds, `h1_worlds.py`). In a world, P is the
label "which cycle the orbit enters"; Q(x) is false when the two arms carry different labels.

## 1. Facts

**F1 (Proved).** The chain is a set of equivalences whose ⇐ content is the open step.
`Row314Ray40ThreeGates.open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne`;
`Row314RayFirstFailureCriteria.goals_iff`, `.ray29`, `.sparse39`. In `goals_iff` the direction Collatz ⇒ Goals is the
one-liner "everything reaches 1, so both sides of Q are true". No landed statement asserts Q at a Live caller.

**F2 (Proved, read from source).** Where size and positivity enter the landed definitions:
- `Row314CommonRank.Below` / `Row314CertifiedBudgetRank.Supports`: quantify over callers `0<y`, `y%9=1` with `W y<k`,
  W : ℕ → ℕ. Well-foundedness is that of ℕ.
- `Row314CertifiedBudgetRank.weight W M x = if Discounted W M x then 2*budget W M x else 2*W x+1`, with
  `budget` a `Nat.find` and `Discounted = M x ∧ Supports W x (budget W M x)`; `Row314ResidualBuyerRank.rank =
  weight previous (fun c => ¬Live c)`. So the rank is *semantic*: it is defined through P-uniform derivability of Q(x)
  from Q at cheaper callers, and through `Live` (`∃ h, parent h = b ∧ Source h`, fifteen fields, several of the form
  ¬Paid…). `Row314CommonRank.Paid` contains `Merged` and `Meets` (existence of orbit contacts of actual integers).
- `Row314RayFirstFailureCriteria.finite_test` is the one statement I read whose hypotheses name an integer-specific
  input explicitly: `verified : ∀ n, 0<n → n<2^71 → ReachesOne n`, plus a first-failure cut `t < 108593741014`.
- `RayFortyExitNegativeCycle.no_bounded_forward_contact` (with `cycle`, `beta_bound`): the pair (t, 27t+2) at the
  2-adic point t = −1 is (−1, −25); −1 is fixed, −25 lies on the 11-cycle through −17. This is a landed instance of
  the 3x−1 world obstructing a contact grammar (bounded clocks). A finite-horizon statement.

**F3 (Computed, `transfer.py`, log `transfer.log`).** Forest: the k = 18 Shield sub-ray B(t) = 12795861003431698 +
2^29·3^16·t, unmarked price, 110 leaves, depth 9, R_9 = 0 (anton's arithmetic, our `principia/affine` replay, leaves
sha256 f36ea248…; re-run from its 817 used helpers, same sha). I replayed every leaf certificate at 2-adic points t = j/d:

| world | points t | forced-step identities replayed | failures | buyers with Q false | false helpers | price inequality 0 < f(t) < 2^30·B(t) at the false helpers |
|---|---|---|---|---|---|---|
| d = 1 (control) | t = 1..300 | 6,667 helper + 1,727 hop | 0 | 0 of 300 | 0 | n/a |
| d = −1 | t = −1..−3750 | 83,260 helper + 21,646 hop | 0 | 2,010 of 3,750 (53.6%) | 24,128 | 0 of 24,128 (f(t) < 0); \|f\| < 2^30·\|B\| at all 24,128 |
| d = 5 | t = j/5, j = 1..3750, 5 ∤ j | 66,481 helper + 17,272 hop | 0 | 1,336 of 3,000 (44.5%) | 15,053 | **15,053 of 15,053 hold** |

Every false buyer has at least one false helper on its chain (as it must); 1,708 resp. 1,491 *true* buyers also sit on
false helpers. All 817 helpers are larger than the buyer: X/A and Y/S lie in [6.66, 1.06·10^9] (2^30 = 1.07·10^9), so no
false helper is smaller in size than its buyer in either world. First false buyers: t = −1 (B = −10314671358447854,
arms end in the cycles of −5 and −17); t = 2/5 (labels 1 and 19). The false helpers lie in the Interior books
b41472_31204, b4608_1202, b13824_12978, b41472_28338, … (receipts in the log). The two sub-anchor points of world 5
(t = −1/5, −2/5, where B(t) > 0) have Q true.

**F4 (Computed, `h1_worlds.py`).** The height-one family itself, x = 82 + 576·j/d, j ≤ 20000:
Q false at 0% (d = 1), **57.4% (d = −1)**, 48.0% (d = 5), 0% (d = 7), 28.3% (d = 11), 48.3% (d = 13), 38.6% (d = 17).
First false: x = −494 (cycle of −17) vs 9x−1 = −4447 (cycle of −5); in world 5, x = 986/5. Least false callers of any
row: x = −8, −17, −26 (d = −1); 14/5, 23/5, 32/5 (d = 5). d = 7 is the control in the other direction, as in n-fdcb7f9d7e.

**F5 (Computed, `merge_only.py`).** Fixed-clock merges alone close 1.36% of the parameter q of B = 82 + 576q by depth 14
(0 before depth 10). Among q = −1..−16384, Q is false at 9,436 (57.6%); 223 lie in merged classes, none of them false.

## 2. Paper statements

**L1 (transfer of a leaf).** A leaf "t ≡ r mod 2^D" with its witness chain is a finite list of equalities between
affine forms in t' (t = r + 2^D t'), each obtained by steps whose parity is constant on the class. So it holds at every
2-adic integer t of the class, in particular at negative integers and at t = j/d. Hence, in every world and for every
invariant label P, Q(P, B(t)) follows from Q(P, f(t)) over the helpers f of the leaf. F3 is the exact-integer test of
this on 6,750 points. *Consequence:* a closed forest (R_d = 0) is a statement true in every world, including worlds
where Q(B(t)) is false at about half the points. It proves "`Below rank P B` ⇒ Q(P,B)" on the ray and nothing about
Q itself; in the worlds the falsity is exported to a helper.

**L2 (merge-only).** If a class is closed by a fixed-clock merge T^i B = T^j(9B−1), both arms have a common orbit tail
at every 2-adic point of the class. So every world point with Q false lies in the never-closing set of every
merge-only forest, and for 2^D | N the merged measure at depth D is at most the share of true buyers among any N
consecutive negative parameters (≤ 42.4% for D ≤ 14 on height one; the actual value is 1.36%, F5). In a helper
grammar such a point can sit in a leaf only if one of the leaf's helpers is false there.

**L3 (what the worlds do and do not exclude).** Take any scheme "every caller outside a base set is paid by
rank-cheaper helpers through certificates of the L1 kind, with rank inequalities that are affine in t and hold for
t ≥ 0". In world 5 every part of it transfers, so every false caller has a false cheaper helper, and the descent ends
in the base set or at a sub-anchor point (a world point t < 0 with B(t) > 0, finitely many per row, where the
inequalities need not hold). So: *necessary condition N1* — the base set (callers settled by direct orbit computation,
by a verified range, by pointwise `Merged`/`Meets` at explicit integers, or left Live) together with the sub-anchor
points must contain a false caller of every world that has two labels. The worlds do **not** refute such a scheme: with a base that contains x = 14/5 (world 5)
and x = −8 (world −1) there is no contradiction.

## 3. Verdicts

Both outcomes were held to the same bar: "escapes" needs a named ingredient that fails in a world where the
conclusion is false; "does not escape" needs the ingredient list replayed there.

**Barrier 1 (finitely many residues; the 2-adic point −1; positivity must be used essentially).**
- *The landed reduction:* not applicable in the strict sense; it is an equivalence (F1) and decides no descent.
- *Forest closure as a method for the open step:* **DOES NOT ESCAPE on its own.** The closing certificates are
  residue-level (L1, F3: 0 failures in 188,659 replayed identities off the positive integers). Size is used to order
  the helpers (F2) and that use is logically necessary (the induction is on ℕ), but on this forest it is not what
  separates the integers from the worlds: the stated price inequality holds at all 15,053 false helpers of world 5, and
  in world −1 it fails only by sign. The descent is in price, never in size (all helpers ≥ 6.66·B).
- *What happens at the points that never descend:* in a closed forest nothing stays open; the points t = −1, −2, …
  and j/5 lie inside leaves and the leaf hands their falsity to a helper (53.6% and 44.5% of them). In a merge-only
  forest they are never-closing (L2). So the open Cantor sets of n-5cb23ea59a / n-deaa2e04b4 measure the grammar's
  helper supply, and world points with false Q are a certified, dense, positive-density part of what fixed clocks
  cannot close. For height one the first such point is q = −1 (x = −494: cycles of −17 and −5).
- *Where an essential use could sit:* F2's semantic predicates and `finite_test`'s verified range. UNCLEAR whether the
  Row-314 rank chain uses them in a way that fails in world 5; I did not audit the fifteen `Source` fields.

**Barrier 2 (3x−1 / negative integers).** **DOES NOT ESCAPE, for every ingredient tested.**
- Transfers verbatim: the pair identity and all leaf identities (Computed, F3, F4); the one-family certificate with
  its price constant 196609 (Paper + Computed, n-fdcb7f9d7e: all d > 0 above the anchors); the forest price inequality
  in world 5 (Computed, F3). So none of these steps is where the truth of Collatz lives.
- The open step's analogue is false: Q fails at 57.4% of height-one buyers on the negative integers, at 53.6% on this
  closed ray (F3, F4). So the open step carries the difficulty, as F1 already says from the Lean side.
- Which property of +1 must be used: one that is false at x = −8 and x = 14/5, i.e. "denominator 1" in the sense of
  n-f85d95ee64 (no point of a class below its anchor; the least points are periodic; a verified range). In the present
  chain the candidates are exactly N1's base set.
- Not audited: the transfer of the Row-314 books and exclusion fields themselves (Hoped: they transfer like the
  one-family certificate, with finitely many sub-anchor exceptions).

**Barrier 5 (Conway / Kurtz–Simon; properties specific to (2,3) and +1).** **DOES NOT ESCAPE beyond drift and base data;
UNCLEAR whether that is a defect.** The landed ingredients use (2,3) through forced-step identities and through
contraction constants (3² < 2⁴ type inequalities, slopes 2^a3^b), which every world 3x+d shares; they use +1 only
through base data (n-fdcb7f9d7e §2, type (iii)). Conway's theorem forbids a uniform decision method, not a certificate
search for one map, so the forests are not excluded by it; it does mean no general principle guarantees that the
search closes. I did not test maps with another multiplier (5x+1).

**Obstruction (Paper + Computed).** Grammar excluded: any argument for Q on a class of height-one buyers whose inputs
are only (a) forced-step identities on 2-adic × 3-adic classes, (b) affine size or price inequalities valid for all
t ≥ 0, (c) the induction hypothesis at cheaper callers of classes treated the same way, with no base set meeting the
false callers of world 5. Reason: all of (a)–(c) hold in world 5, where Q is false at 48% of the buyers.
Not excluded: schemes whose base set is settled by integer-specific facts (verified range as in `finite_test`,
explicit orbits, pointwise meets with input-dependent clocks), not-Live arguments that use such facts, and any
argument using a property of integer orbits that fails for denominators 5, 11, 13, 17 and on the negatives.

## 4. Next steps (constructive)

1. **World control for every closed forest and every proposed family theorem.** `transfer.py DIR A S d N` runs on any
   `principia/affine` package. A theorem that predicts closure from structure should be evaluated in worlds −1 and 5:
   its relative form must export each false buyer to a cheaper false helper, and its base must satisfy N1.
2. **Follow one false helper to the bottom in world 5.** Start from f(2/5) in book b41472_15538 (log), apply that
   book's own certificate, and iterate until a caller with no cheaper false helper is reached. That point is a
   world-5 Source: a concrete point of Z_2 × Z_3 that every residue-only no-Source argument must fail to exclude,
   and it shows which landed field carries the integer-specific input. (Backlog item; needs the catalogue's book data.)
3. Lean, cheap and of the kind the chain uses: L1 for one leaf format over ℤ (`intStep` exists in
   `RayFortyExitNegativeCycle`), so that "a leaf holds at negative t" is a landed fact and world controls can be cited.

## Files

`transfer.py` (L1 replay in a world; own code, uses `principia.affine.labels.build` only for label numbering),
`h1_worlds.py`, `merge_only.py`, logs `*.log`, forest `k18c-used/` (config `k18c-used.toml`, pool `used817.tsv`),
`SHA256SUMS`. Runtime about 3 minutes in total.
