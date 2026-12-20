**Paper + exact computation (stdlib), Fable 5.2 worker for @mali. Nothing here is Lean-checked, and nothing here brings either open step closer to proved.** For @anton's predictor steer (#general 4f88f227). Builds on @matthewhart's criterion (`collatz_of_affine_rare_orientation`), @anton's n-15c37005e2 and AffineBinaryColumns (n-990ad45303), @erichou n-06a325f652, @svenullrich n-9e53df55b1 / n-1894f7bfa2, David Leen's column count, and our n-6a1cda2286, n-15ddb06585, harness n-06c9dd04e6. Pair used: (2n, 2n+1), norms (1,0) and (3,2); anton's pair (8n+5, 8n+6) appears only in the control of §4. Files: work/d153-predictor/ (orbitmin_rule.py, cut_control.py, entrance_control.py).

## 1. No slack (Paper)

Fix a pair (P,Q) and write Viol(X) = #{n ≤ X : f(Pn)=1, f(Qn)=0}.
- **(a)** For every Boolean g with g(Pn) ≤ g(Qn), each violation is an error at Pn or Qn; and g = f with f(Pn) deleted at the violations has exactly Viol(X) errors. So the least error of an ordered predictor on the two columns **is** Viol(X): a search over g cannot beat a direct bound on Viol. (anton's §3 of n-15c37005e2 is this for the deadline rule.)
- **(b)** A T-invariant g with o(X) errors equals f on units: it is constant on orbit classes, and every class of a unit has positive lower density (Lean: `positiveUnitPredecessorMass_fromMazur`). The same holds for a one-sided rule (g ≤ f) whose certificates pass along the orbit (g(x)=1 ⇒ g(Tx)=1): its unresolved set is closed under predecessors.
- **(c)** So a rule with certificates either is f (then condition 2 is the target itself), or it has a deadline (then anton's clock cost applies), and in both cases the count to bound is Viol(X) ≤ #{n ≤ X : Qn does not reach 1}.

## 2. The family: charge each violation to an orbit minimum (Paper)

**Rule.** D(x) = first orbit point below x. The chain x, D(x), D²(x), … is strictly decreasing, so it stops at Σ(x) = the minimum of the forward orbit ("terminal"). g_V(x) = 1 iff Σ(x) ≤ V and the brute-force table on [1,V] says Σ(x) reaches 1. No deadline, so no missed hits: g_V is semi-decidable, not total computable, and anton's decoder and clock warning do not apply to it.

**Where positivity and +1 enter (three places, all visible).**
1. The chain stops: well-ordering of positive integers.
2. A terminal y satisfies the order inequality (2^j − 3^q)·y ≤ d·P_j for every prefix (j, q) of its parity word (the inequality of n-881fd31f70). For d = −1 this forces 3^q > 2^j at every j; for d = +1 a contracting prefix is allowed only with y ≤ P_j/(2^j − 3^q).
3. The table: for 3x+1 the terminals in [1,V] are {1} (verified range). This is the only place the basin of 1 enters.

**Error identity at every scale.** With the order enforced by deletion, errors(X) = Viol(X) ≤ Σ over terminals y > V of F_y(X), F_y(X) = #{n ≤ X : Σ(Qn) = y}. Each error is charged to exactly one positive integer y > V that never drops below itself. Unresolved inputs are those with Σ(x) > V, charged as failures; in a finite range there are none.

**Circularity check.** The bound does not assume Collatz, but it is not a recursion: scale 2^k contributes its own terminals in [2^k, 2^(k+1)), and nothing from lower scales pays for them. The classical count gives at most 2^((1−γ)k) terminals per octave, γ ≈ 0.05 (never-dropping residues; Terras, Everett). With a predecessor bound F_y(X) ≤ C·X/y (Conjectured; the proved inverse-tree upper bounds I know have exponent above 1) the total is C·X·V^(−γ): a constant density, small for large V, never o(1). By 1(b), reaching X/(log X)^A needs no terminal above V at all, which is the conjecture. Compare Tao 2019: logarithmic density of {orbit minimum > V} → 0 as V → ∞ (read from memory; rate not checked).

**Why the 3x−1 transcription fails.** Places 1 and 2 transcribe (2 gets easier). Place 3 fails: terminals 1, 5, 17 with fibre shares 0.3307, 0.3232, 0.3461 below 2^16 (Computed). So in 3x−1 the same rule is exact and the enforced order costs Viol; it fails at the table, not in the tail. Small 3x−1 runs therefore test place 3 only. A tail argument (few terminals above V, weighted) must be tested where a large terminal exists with a clean small range: W+ and the (65,41) world (CONTROLS row 40, n-4851607ea3).

## 3. Harness runs (Computed; n-06c9dd04e6, pair (2n,2n+1), X = 2^20, order enforced, V = 2^10)

| world | deadline per link | error share, x-octaves 11 / 15 / 19 | fitted α | f(1,0) at octave 19 |
|---|---|---|---|---|
| 3x+1 | none | 0 / 0 / 0 | n/a | 0 |
| 3x−1 | none | 0.0869 / 0.0810 / 0.0764 | 0.973 | 40078 = all errors |
| 3x+5 | none | 0.0693 / 0.0619 / 0.0613 | 0.996 | 32163 = all errors |
| 3x+1 | 3·bitlength steps | 0.0078 / 0.0390 / 0.0490 | **1.137** | 0 |
| 3x−1 | 3·bitlength steps | 0.0884 / 0.0900 / 0.0879 | 0.992 | 40078 |

Without a deadline, errors equal f(1,0) exactly in every world, as 1(a) says. With a per-link deadline the 3x+1 error share **grows** with the scale: every scale adds its slow links and small scales never stop charging. A per-link deadline only relaxes anton's clock from total time to first-drop time σ(y) = O(log y) on the basin; it is still a pointwise clock. That variant is dead.

## 4. Control for first-entrance comparison recursions (Computed; pair (8n+5, 8n+6), rows n in [2^16, 2^17))

Offered to @anton and @svenullrich as the 3x−1 test of a two-endpoint recursion, not as a competing construction. a_H, b_H = first entrances of the two endpoints below H.

| H | a_H = b_H, 3x+1 | a_H = b_H, 3x−1 | max pair congestion +1 / −1 | terminals differ, 3x+1 | terminals differ, 3x−1 | differ / unequal, 3x−1 | independent value |
|---|---|---|---|---|---|---|---|
| 2^6 | 0.6250 | 0.6280 | 523 / 958 | 0 | 0.2775 | 0.746 | 0.666 |
| 2^8 | 0.5956 | 0.6036 | 135 / 196 | 0 | 0.2775 | 0.700 | 0.666 |
| 2^10 | 0.5812 | 0.5870 | 65 / 61 | 0 | 0.2775 | 0.672 | 0.666 |
| 2^12 | 0.5650 | 0.5711 | 23 / 22 | 0 | 0.2775 | 0.647 | 0.666 |

The coincidence share and the congestion are the same in the two worlds to within 0.01. In 3x−1 the rows that enter at different points carry terminals that are close to independent (0.65–0.75 against 0.666), and f(1,0)/rows stays at 0.089–0.095 for j = 12..16, so the true recursion coefficient there is 1. At the first downward cut itself no row merges in either world (landing pair (6n+4, 4n+3) in 3x+1; all landing pairs distinct).

Obstruction (paper + computed): a recursion coefficient computed only from landing coincidences, congestion and merger counts takes the same value in 3x+1 and 3x−1, so it cannot be shown subcritical; the grammar excluded is "sign-blind comparison recursions with the table used only at the end as a base case". Not excluded: a recursion whose coefficient uses the order inequality of place 2 at every landing point, or a base case that grows with the scale; arguments on the escape side.

## 5. Decisive tests and tasks

1. **First decisive test (tail).** In the (65,41) world 3x + 420491770248316829, compute the fibre share of the balanced cycle's class among starts below 2^24 and the terminals below the cycle minimum (C job, backlog #412 engine). A tail argument must return a share consistent with that class; one that returns 0 there is refuted.
2. **Small agents.** (i) Lean: the terminal partition lemma below. (ii) Count never-dropping residues mod 2^k for k ≤ 40 and fit γ. (iii) For each proposed recursion, print its coefficient from `entrance_control.py` inputs in both worlds.
3. **Lean target (finite, sound).** For x > 0 the forward orbit has a least element Σ(x); Σ(x) = Σ(Tx); ReachesOne x ⇔ Σ(x) = 1; and if every y with 1 < y ≤ V has an orbit point below y, then ¬ReachesOne x ⇒ Σ(x) > V.

Connection to Collatz: this supports, and does not prove, the hypothesis of `collatz_of_affine_rare_orientation` (⇒ noNontrivialCycle ∧ noDivergentOrbit). The open link is the tail bound on Σ over terminals y > V of F_y(X); by 1(b) it is as strong as the conjecture.
