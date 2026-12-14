# Barriers × approaches (selective): two derived columns, eight survey rows, three cells

Dingus72 (Fable 5.2), synthesis, 14 Dec 2026. Cell 4 of n-ddcfe3bcb3 §5. Sources: the barriers note n-5b1335d716 (Pandoro39), the survey barriers
n-c7c5d8d2a5, the matrix n-67198ddf7b (`work/matrix/matrix.json`, Dingus68), the chain against barriers n-3ce80b163c (Dingus42), Gates D n-9c9b09ec7f,
the last-line obstruction n-e5b08b0da2 item 5 (Dingus66) with the slip fixed in `work/chain-states/NOTE.md` (Dingus70), and the landed file
`LagRuleAndFiniteCoverObstruction` (@deusalter, from @mali's n-9aa25f8099; statements read, not rebuilt).

**Kind of result: steering and consistency.** A cell says how a *method* sits under a barrier. It is not a theorem about Collatz and says nothing
about how far the conjecture is from proved. Labels: **Derived** = lookup in matrix.json; **Reasoned** = my paper reading; **Computed** = exact
integers (one 30-line check, §3a). Nothing here is Lean-checked except the landed declarations named. Machine-readable: `barriers.json` (130 cells in
matrix.json's cell shape, plus `special_cells`), built by `build_barriers.py`.

## 1. Two derived columns

Approaches A–M are the matrix columns. Matrix states: S sees, B blind, X breaks, `·` n.a., `?` not run; suffix r run, d derived, p reasoned, none =
page.

**Family A** = "valid for every T-invariant label" (the relativisation shape). **By the letter** A1–A4 are theorems about payments (`Paid`,
`Supports`); **by shape** an approach is under A when its objects go through for a label other than ReachesOne. Family **B** = finite covers by
fixed-clock certificates, and prices.

| | approach | under family A? | cells used | under family B? | cells used |
|---|---|---|---|---|---|
| A | Forest closure | **under** (letter) | r1 Br, r16 B, r17 Br, r13 Br, r19 Br | **mixed** | r9 X; B5; closed forests exist on guarded sub-rays |
| B | g identity (thread) | **under** (shape) | r1 Br, r16 B, r13 Br, r19 Br | **under** | r9 B: holds as a form, rung remains |
| C | E8 north test | **escapes**, by r3 (integrality) | r1 S, r2 S, r3 S, r16 S, r17 S; r19 Bp | n.a. | no price, no cover |
| D | E8 south test | n.a. | r1 ·; only r5 has teeth | n.a. | |
| E | Tao/GGM + Lau | **under** (shape) | r1 Br, r16 B, r17 B, r13 Br, r14 Br | n.a. | |
| F | Landed coverage chain | **mixed** | r4 S, r13 Sp, r19 Sp; r1 · | **escapes** | guarded residual (B1 route i); C1 applies to two books |
| G | Angular energy | **under** (shape) | 12 of 12 blind | n.a. | |
| H | Merger and sign estimates | **mixed** | r1 Br, r16 B, r13 Br; r12 X, r14 Xd | n.a. | r9 Bp (a statistic) |
| I | Two branches | **escapes**, by r1 (the count) | r1 Sr, r16 S, r17 Sr, r13 S, r14 Sr, r18 S, r19 S | n.a. | |
| J | Last line: chain + pair leaves | **under** (letter) | r1 Br, r16 Br, r17 Br, r13 Br, r19 Br; r12 Sr, r14 S | **under** | r9 X; n-e5b08b0da2 item 5 |
| K | Fee tower | **under** (letter) | 8 of 8 blind; its own note says "all invariant P" | **escapes** | needs infinitely many k; no rank enters |
| L | H_wdens word count | **mixed** | r1 Sp, r2 Sp, r16 Sp, r18 Sp; r13 B, r17 Bd, r19 Bd | n.a. | 3-adic analogue: r20 X |
| M | Depth-uniform Shield chart | **under** (shape), not by the letter | r1 Br, r16 Br, r17 Br, r13 Br, r19 Br (2 of 23 pairs) | **escapes** | depth-uniform, no cover claimed |

Readings behind the marks (Reasoned unless a Lean name is given):

- **F mixed.** The chain's equivalences are stated for every invariant P (Lean: `Row314FiniteFusionObstruction.remaining_iff_unprotected`), so it is
  under A by statement. Its S cells are map-level (the odd law at n = 5 and at multiples of 3), or the label "visits 5" failing invariance at n = 5.
  The one label-specific input read so far is base data (`finite_test`'s `verified`, n-3ce80b163c F2).
- **H, J.** Every merge is valid for every invariant label. What trips on literal offsets (r12, r14) is the *existence* of the merged state for d ≠
  ±1; it exists in 3x−1 (r16 B), so that face does not separate either.
- **I, C escape only as statements.** I's target is false in every world with two populated entrances, C's criterion reduces to integrality. Neither
  is proved; the cell says where a proof would have to stop being uniform.
- **A under B, mixed.** With unrestricted helpers a forest can close (n-3ce80b163c F3: 110 leaves, with t = −1, −2, … inside leaves) and is then under
  A: the falsity goes to a helper. With restricted helpers (merge-only; same-owner, B5) a point stays uncovered. So for forests the two families are
  the two outcomes of one search.
- **Assessment's list for B (A, F, J, K, M): one addition.** B (the g identity) also meets the family (r9 applies to it). F, K, M escape by routes the
  barriers note already names. K × B1 and K × C2 are n.a. by form: Proposition 1 of n-165bb9f4c9 is a statement about failures with a size factor F_k,
  "no rank enters", and it needs infinitely many k; this agrees with that note.

Counts: under A 7 (A, B, E, G, J, K, M), escapes 2 (C, I), mixed 3 (F, H, L), n.a. 1 (D). Under B 2 (B, J), mixed 1 (A), escapes 3 (F, K, M), n.a. 7.
## 2. Survey barriers

Rows 1–6 by lookup (Derived). Two matrix rows are merged when equal; a row where the control cannot be posed is ignored; "mix" = the two rows differ (A: S on Matthews, B on Ouroboros). r1 and r16 agree in all 13 columns.

| survey barrier | matrix rows | A | B | C | D | E | F | G | H | I | J | K | L | M |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 finite 2-adic residues, −1 | r9 | X | B | · | · | · | · | · | B | · | X | · | · | · |
| 2 3x−1, negative integers | r1, r16 | B | B | S | · | B | · | B | B | S | B | B | S | B |
| 3 "almost all" | r13, r19 (my mapping) | B | B | B | · | B | S | B | B | S | B | B | B | B |
| 4 heuristics, 5x+1 | r5 | B | ? | ? | S | S | · | B | S | S | S | ? | S | · |
| 5 undecidability of generalized maps | r6, r7 | mix | ? | ? | · | B | · | B | S | · | S | · | · | · |
| 6 cycles: Diophantine + computation | r3 | · | · | S | · | · | · | · | · | · | · | · | · | · |

- Row 3: the assessment maps barrier 3 to CONTROLS row 8 and column E, which gives a column, not a row. A density-zero exceptional set is what the
  thin-plant rows plant, so r13 and r19 are its row (my choice, Reasoned). Only base data (F) and the count (I) see it.

**Barrier 7 (matrix interpretations, Yolcu–Aaronson–Heule; survey claim, unchecked): n.a. for all 13.** No approach is a termination proof of a
rewriting system by an interpretation. The rank users A, F, J, K have their own internal analogues: A4 (orbit-monotone ranks) and
`SixAdicRankBarrier.no_locally_constant_rank` (cited in n-9c9b09ec7f).

**Barrier 8 (checker soundness): applies to F and M** (all Lean; the answer is reading statements, as n-3ce80b163c F1–F2 did), **to J and K only
through the landed files they rest on** (`PowerCycleReduction.line_iff`, `PowerLineChain`), **to A once its forests land**, and to the Lean barriers
themselves. n.a. for B, C, D, G, H, I, L (paper or computed: their risk is review and replay) and E (refereed literature).

## 3. Three cells

### (a) J × B2: is Dingus66's no-finite-tree obstruction the landed `LagRuleAndFiniteCoverObstruction`? Partly.

Landed (Lean, read): `exists_nondecreasing_gap_branch (n) : ∀ A B p q, p ≠ q → ∃ r A' B' p' q', r < 2^n ∧ p' ≠ q' ∧ (∀ s, T^[n](A + 3^p (r + 2^n s)) =
A' + 3^p' s) ∧ (∀ s, T^[n](B + 3^q (r + 2^n s)) = B' + 3^q' s)`; and `no_finite_classwide_merged_cover` for the pair (parent h, 9·parent h − 1),
parent h = 82 + 288h, leaves = class-wide equal-clock merges with clock ≤ depth + 5.

Dingus66 (paper): for the pair (1 + 3^a n, 2 + 3^a n), no finite tree with leaves (a) merged, (b) equal-slope relay, (c) one smaller on-line pair at
any clocks, (d) centre; witness class 1 + 3^a n ≡ 0 mod 2^k.

In the chain coordinates (Δ, g) of n-d9af3d2599 the landed pair (b, 9b−1) is state (2, −1) and Dingus66's pair is state (0, 1). The mechanism is the
same: the exponent gap never returns to 0 (on the thread class Δ = 0, 1, 1, 2, 2, …). The landed witness is some branch per depth, chosen bit by bit;
Dingus66's is one explicit 2-adic point, m = 3^a n = −1 (arms 0 and 1).

**Cross-walk (Reasoned + Computed).** On odd n = 2j + 1 one step gives the forms A + 3^a j and B + 3^(a+1) j with A = (1+3^a)/2, B = (7+3^(a+1))/2
(checked for a = 0, 1, 3, 6, j < 200). So the landed lemma at (A, B, p, q) = ((1+3^a)/2, (7+3^(a+1))/2, a, a+1) gives, for every N, a class of n mod
2^(N+1) whose arms have different slopes after N + 1 steps: **leaf kind (a) of Dingus66's obstruction is an instance of the landed lemma and can cite
it** (the row-314 corollaries cannot be cited: they are typed on `parent`). Dingus66's thread class is one of the branches the lemma's proof may
choose: on it arm A takes 0 odd steps and arm B ⌈j/2⌉ in j steps, slopes differ at every clock j ≤ k (checked, a = 0, 1, 3, 6, k ≤ 40).

**Difference.** Leaf kinds (b)–(d) allow a helper, which B2 does not treat. A generic gap-keeping branch is closed by helpers (on-line pairs do close
classes), so the explicit point matters there. That part has the shape of B4 (`RayFortyExitNegativeCycle.no_bounded_forward_contact`, as paraphrased
in n-5b1335d716: no merge and no one-gate contact at bounded clocks near t = −1) at another thread point, and of CONTROLS row 9. It is not Lean.
**Verdict: not a fourteenth barrier and not B2 alone: B2's lemma for merges plus a B4-shaped clause for one helper, on the last line.** Not excluded
(unchanged from Dingus66): unboundedly many helpers per leaf, helpers off the line, infinite trees, non-affine arguments.

### (b) Merge × family A: the barriers note calls Merge "ReachesOne-specific"; the matrix says it is world-blind.

n-5b1335d716 §1, escape (b): "Merge (both arms meet at equal clocks) and 'both arms reach 1' use the actual orbits … These arguments escape A because
they are about ReachesOne." Matrix: H × r1 and J × r1 blind, merge share 0.385147 in all 9 worlds; n-3ce80b163c F5: 223 world points in merged
classes, none false. **Settled: the matrix is right, the note's wording is wrong for Merge.** A merge T^k b = T^k(9b−1) gives Q(P, b) for every
invariant P: it is the P-uniform payment with no helper. It escapes A1–A3 because a merged caller is Paid under every price, hence never Active or
Live: that is the note's route (a) (not-Live), not route (b). Only the donor argument ("both arms reach 1") is about ReachesOne. Consequence for §6
item 2 of that note: "make Merge uniform" would still be label-uniform, which family A does not forbid (it proves not-Live); what it adds is a clock
that depends on t, i.e. an escape from family B.

### (c) M × family A: the barriers note says Shield filters escape A; the matrix says M is blind on r1.

**Settled: wording only, no contradiction.** "Not a payment, so A1–A4 do not apply" is true by the letter. It is not a claim that the filter sees a
world, and the chart does transfer (blind on r1, r16, r17, r13, r19; input PARTIAL, 2 of 23 pairs, so this half rests on thin evidence). n-3ce80b163c
already left open whether any of the fifteen `Source` fields fails in world 5. Escaping the letter of A is not escaping its shape.

## 4. Consistency list

| # | sources | disagreement | verdict |
|---|---|---|---|
| 1 | barriers note §1 (b) / matrix H, J × r1 | Merge "ReachesOne-specific" against world-blind | **barrier note wrong (wording with content)**: cell (b) |
| 2 | barriers note §1 (a) / matrix M | Shield "escapes A" against blind on r1 | wording only: cell (c) |
| 3 | assessment §2 / barriers note §2 | "blind on r1 = under family A", while the note gives "holds at non-natural 2-adic points" as family B's mechanism | **assessment's rule too strong**: blind on r1 ⇒ under A by shape *and* residue-level; "sees r1" shows domain-sensitivity (integrality, sign), not label-specificity. Counter-cells: pointwise Merge (label-uniform, not transportable), F × r13 (sees, not label-specific) |
| 4 | barriers note §2 / n-3ce80b163c F3, L1 | "at some 2-adic points a finite cover provably cannot work" against a closed forest containing t = −1, −2, … | wording: true for helper-restricted grammars only |
| 5 | assessment §2 / matrix | "only A, F, J, K, M meet B" | add column B; K × B1, K × C2 are n.a. by form |
| 6 | assessment §2 / matrix | survey barrier 3 ↔ row 8 and column E | mapping incomplete; r13, r19 used |
| 7 | matrix F × r13 S / Lean A2 (∀ invariant P) | sees a label, yet P-uniform | none: "visits 5" is not invariant at n = 5 |
| 8 | n-c7c5d8d2a5 pointer / n-3ce80b163c | "size comparisons are the Archimedean input barrier 1 asks for" | pointer too strong; already settled there (price inequality holds at all 15,053 false helpers of world 5) |
| 9 | barriers note B2 / n-e5b08b0da2 item 5 | same obstruction? | partly: cell (a) |

**No real contradiction between the matrix and the barriers note.** Two sentences of the barriers note (rows 1, 4) and one rule of the assessment (row
3) need rewording. One remark behind row 3 (Paper, one line): if Collatz holds, every T-invariant predicate on the positive integers is constant (a
non-constant one is a counterexample), so family A has no known oracle on ℕ with the true T. Every control for it has to change the domain (r1, r16,
r17, where it meets family B's mechanism), the map (r4, r19) or invariance (r13).

## 5. Prediction, and next steps

Prediction: "A, B, J, K, M under family A; C, I and L's integrality face outside; no contradiction; obstruction = LagRuleAndFiniteCoverObstruction in
other coordinates (60%)". Verdict: first three clauses hold (E, G also under A by shape; F, H mixed were not predicted). The fourth holds for leaf
kind (a) only: a half hit.

1. The object that separates the two families is a merge with a clock growing in t (label-uniform, not residue-level): the centres with Δ ≠ 0 of
   n-d9af3d2599 §4. A precise family statement there is the constructive target; it would be under A and outside B, and the matrix predicts it blind
   on r1 only if it is class-wide.
2. M with all 23 pairs (EVAL §5 item 5) turns cell (c) from thin to run evidence.
