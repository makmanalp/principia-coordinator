# Draft G audit: papers/07-affine-rank.tex vs Lean ledger

Files read (all sorries=0 on the ledger listing): Collatz/Community/Ledger/AffineCriterion.lean (+ AffineCriterionBase defs:
AffineForm, orientCount, RareOrientDyadic; Transfer/Steer only to confirm `transfer_decay` and `exists_steering_guarantee`
are proved theorems, not hypotheses), AffineRankRigidity.lean, AffineRankAdaptive.lean, PairedItinerary.lean (`upper z := 3*z-1`).
Statements and the defs they use were compared; proofs only where needed to see whether an input is assumed.
Lean "Collatz fails" is `¬(NoNontrivialCycle ∧ NoDivergentOrbit)` (the project's official open steps); the paper's
"Collatz fails" (some n does not reach 1) is the standard equivalent, used the same way in AffineCriterion's `collatz_iff_*`.

| draft | result | Lean decl | verdict | reason |
|---|---|---|---|---|
| G | Thm `adaptive`: if Collatz fails, ∃B, infinitely many k s.t. every nonzero affine functional over any field on columns 1, f(3^{a_i}n+b_i) is nonzero on > 2^k/k^B rows of I_k | AffineRankAdaptive.`AR.simultaneous` + `AR.separates_of_failure` + `AR.inv` (agree := rfl); paper cites `AR.robust_columns` | SAME, but only by composition (no single packaged decl); the cited `robust_columns` is the binary-column special case (WEAKER-in-Lean) | `simultaneous` has exactly the conclusion `∃ B, ∃ᶠ k, ∀ K [Field K] a c, (∃ i, a i ≠ 0) → 2^k < k^B * #{n ∈ [2^k,2^{k+1}) : c+Σ a_i[..] ≠ 0}` for arbitrary injective forms `s : ι → F`, but takes `Separates f` and `inv`; these are discharged by `separates_of_failure fail` and `inv`. The only named decl with failure hypothesis is `robust_columns`, restricted to columns g(2^d n + r_i). Transport is NOT a hypothesis (see below). Pure-constant functional (a = 0, c ≠ 0) not covered in Lean; trivial. |
| G | Thm `fixed`: if Collatz fails, columns 1, f(P_1(n)),…,f(P_m(n)), P_i = 3^{a_i}n+b_i distinct, are linearly independent over every field after deleting any negligible set of rows | AffineRankRigidity.`AR.open_steps_of_affine_dependence` (also `AR.missing_orientation`, `AR.full_rank`) | SAME (contrapositive form) | Lean: injective `s : ι → F` (F = {a : ℕ, b : ℤ}, i.e. 3^a n + b), any `Field K` (any characteristic), `∃ i, a i ≠ 0`, `rel : ∀ᶠ n in sparse, c + Σ a_i·[reachesOneBool(3^{a_i}n+b_i)] = 0` ⇒ `NoNontrivialCycle ∧ NoDivergentOrbit`. `sparse` = sets whose complement in [2^k,2^{k+1}) is o(2^k/k^b) for every b — exactly the paper's "negligible" complement. Pure-constant case omitted in Lean (trivial; `often_true` shows sparse ≠ ⊥). |
| G | Lemma `single`: every list of ≥3 distinct forms has a finite branch on which, at the first collision, some form has no partner | AffineRankRigidity.`AR.singleton` | SAME | `[Finite ι] [Nonempty ι]`, `three : ∀ i j, ∃ k ≠ i, j` (≥3 elements), `Injective s` ⇒ `∃ r d, Before s r ∧ ¬Injective (child r d) ∧ ∃ i, ∀ j ≠ i, child r d i ≠ child r d j`. `F.step` is the paper's binary step (n=2u+e then T); `Before` = path through collision-free tuples. |
| G | eq. (pair) (Hart consequence, text, l.14-18): Collatz fails, P≠Q integral affine with positive odd slopes ⇒ ∃B, #{n∈I_k: f(P n)=1, f(Q n)=0} > 2^k/k^B for infinitely many k; either orientation | AffineCriterion.`collatz_of_affine_rare_orientation` (contrapositive), from `hart_affine_bidirectionality` | STRONGER-in-Lean (harmless) | Lean bound is 2^k/(log 2^k)^B = 2^k/(k log 2)^B > 2^k/k^B; counts on Ico(2^k, 2·2^k); needs only P.norm ≠ Q.norm (odd slope ⇒ norm = itself, `AffineForm.norm_of_odd`). Both orientations, separate k sequences. Analytic inputs `transfer_decay`, `exists_steering_guarantee` are proved theorems (files sorries=0), not hypotheses. |
| G | Transport lemma `AR.send` as stated in text (l.109-118): distinct P,Q, a>0, w=z+3^h t, h≥1, 3∤z, side ⇒ subprogression w=y+3^e t, u,v>0,l with T^l(P(u+vt))=w, T^l(Q(u+vt))=3w−1, av/3^e ∈ (2/3,1) or (1,4/3), for all large t | AffineRankAdaptive.`AR.send` (def `AR.Send`, `AR.Band`) | STRONGER-in-Lean (harmless) | Lean: no h≥1 needed, identities hold for all t (not just large), `Band false`: 2·3^e<3av ∧ av<3^e; `Band true`: 3^e<av ∧ 3av<4·3^e; `upper w = 3w−1`. Proved, not assumed. |
| G | Remark l.134: binary columns f(2^d n + r), one per distinct form; Thm `adaptive` survives a predictor g agreeing with f off a negligible set | AffineRankAdaptive.`AR.robust_columns` | SAME (for the binary-column example) | `fail`, `inj : Injective (i ↦ col d (r i))`, `good : g =ᶠ[sparse] reachesOneBool` ⇒ same conclusion as `simultaneous` for columns g(2^d n + r_i). The general-forms predictor version (any 3^{a}n+b) has no packaged decl (would need `simultaneous` + pullback of `good` through 3^a n + b with possibly negative b; `sparse_affine` is stated for b : ℕ). |
| G | Remark l.134: a rank defect on every sufficiently late interval for such a predictor would prove Collatz | AffineRankAdaptive.`AR.open_steps_of_adaptive_rank` | STRONGER-in-Lean (harmless) | Lean hypothesis is weaker than exact defect: `∀ B, ∀ᶠ k, ∃ K field, a ≠ 0, c` with k^B·#(nonzero rows) ≤ 2^k; field/coefficients may vary with k. |
| G | Merger step in proof of Lemma `single` (two forms merge on a finite branch; kelvinleung) | AffineRankRigidity.`AR.F.merger` (private; uses `det_merger`) | SAME (proof ingredient, not a stated result) | ∃ t r, ∀ n, T^t(p(r+2^t n)) = T^t(q(r+2^t n)). |
| G | Abstract claims (independence over every field off sets smaller than every inverse-log proportion; common dyadic intervals with field chosen after rows) | as for `fixed` / `adaptive` | SAME | no claim beyond the two theorems. |
| G | Residue table, rational-branch argument, "second rational choice" (inside proof of Lemma `single`) | AR.PairedRigidityStart.`residue`/`no_partner`, PairedRigidityEnd.`center_avoids_neg_one`, `AR.finish`, `AR.no_full_tree` | paper only (proof internals; formalized as lemmas, not separately claimed) | not stated as results. |

## Transport lemma: hypothesis or not?

The paper says (l.109) "Its proof uses one more arithmetic input, the transport lemma AR.send of Sven Ullrich", and in the
sources (l.137) "The two external inputs are Hart's criterion and, for the last theorem, Ullrich's AR.send." In Lean,
`AR.adaptive` does NOT take transport as a hypothesis: it builds `have go : CanSend := ... exact send ne ha side unit`
from the proved theorem `AR.send` (same file, sorries=0), and `simultaneous`/`robust_columns` inherit no transport
hypothesis. `CanSend` appears as a hypothesis only of the auxiliary `AR.batch`, which is always fed `send`. So there is no
HYPOTHESIS-NOT-STATED here; if anything the paper undersells the status (calling it an "external input" without saying it
is Lean-proved). The only hypotheses of `simultaneous` beyond the paper's (`Separates f`, `inv`, `agree`) are exactly what
Theorem `fixed`'s hypotheses give via `separates_of_failure` (Hart) and `inv` (reachesOneBool is shortcut-invariant).

## Notes on the non-SAME rows

- Thm `adaptive`: paper "Under the hypotheses of Theorem fixed, there are an integer B and infinitely many k such that every
  nonzero affine functional over any field is nonzero on more than 2^k/k^B rows in I_k." Lean `AR.simultaneous (s) (pred)
  (agree : pred =ᶠ[sparse] (fun n i => f (argument (s i) n))) (inv) (sep : Separates f) (inj) : ∃ B, ∃ᶠ k in atTop,
  ∀ (K : Type*) [Field K] (a) (c), (∃ i, a i ≠ 0) → 2^k < k^B * ((Ico (2^k) (2*2^k)).filter (c + Σ a i * [pred n i] ≠ 0)).card`.
  Instantiating f := reachesOneBool, pred := the true rows, sep := separates_of_failure fail gives exactly the theorem
  (minus the trivial pure-constant case). No declaration states it with `fail` directly; the paper's pointer
  `AR.robust_columns` states it only for columns f(2^d n + r_i), i.e. forms `col d r_i` — a special case of the theorem
  (all forms 3^a n + b are reached as `col`s only in this restricted way). Pedantic: Lean quantifies over fields in one
  universe per instantiation; harmless (finitely generated subfields).
- eq. (pair), `AR.send`, open_steps_of_adaptive_rank: Lean is stronger than the text; no action needed.

## Could not check
- Did not run `#print axioms` (read-only task); relied on the ledger's sorries=0 listing and the project's no-axiom rule.
- Did not trace `NoNontrivialCycle`/`NoDivergentOrbit` definitions; treated `¬(both)` as the standard equivalent of "Collatz fails".
