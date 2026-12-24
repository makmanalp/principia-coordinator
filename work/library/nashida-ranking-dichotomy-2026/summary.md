# nashida-ranking-dichotomy-2026

Hiroyuki Nashida (GitHub harappa), "Synchronized rankings of generalized Collatz maps: a dichotomy, and a barrier for
automatic well-founded orders in every base", preprint r2, 21 Dec 2026, Part IV of a series on termination certificates.
doi:10.5281/zenodo.25465940 (corpus W7253348300); github.com/harappa/collatz-synchronized-ranking-dichotomy, tag r2 =
commit 8b3e7713032c (Lean v4.34.1). Unrefereed; substantial AI assistance disclosed (Claude); "no review by human experts".

Read (Sorbet362, 24 Dec): whole extracted text; statements, Sections 1, 8, 9, 10 and Appendix A closely; proofs skimmed,
not checked. Lean not built or read beyond the listings printed in the paper.

## Definitions
T = shortcut map. A relation on N is k-automatic if one DFA reading the base-k digit pairs of (y,x), least significant
digits aligned, shorter padded with 0, recognizes y < x in the relation (Def. 2.1). "Transitive and well-founded" is the
assumption; totality is not assumed.

## Main theorems (the paper's statements, paraphrased only in notation)
- **Theorem A (= Thm 5.16).** For k >= 2 there is no k-automatic, transitive, well-founded relation with T(n) below n for
  every n > 2.
- **Theorem B (= Thm 6.4, Cor. 6.5).** D a union of classes mod 2^c containing all odd numbers, T_D the first-return map.
  No such relation has T_D(n) below n for all n in D, n > 2. In particular none for the Syracuse map on odd n >= 3.
- **Theorem C (= Thm 3.4, Cor. 3.5).** Phi with k-automatic graph (N states), f with n <= c f(n), Phi(f(n)) < Phi(n)
  outside a finite F. Then f^j(n) < k^N (k (k^N (kn+1)) + 1) while the orbit avoids F. Hence no k-automatic-graph ranking
  of T. Thm 3.7: same with < replaced by an automatic irreflexive transitive order with finite lower sets.
- **Theorem 6.18 (bounded waiting).** For every k-automatic transitive well-founded relation and all B, r >= 1 there is x
  with T^i(x) > B for 0 <= i <= r and T^d(x) not below x for every 1 <= d <= r. Cor. 6.19: no descent for all n >= X0.
- **Theorem D (= Thm 4.3, Prop. 4.5, Cor. 4.10).** g in F(M): on each class mod M either halt or x -> (A x + b)/d with
  gcd(A,M)=1, d | M, positivity preserved. Abstraction graph on residues. With no neutral cycle, equivalent: (a) some base
  k, a ranking with k-automatic graph and finite fibres; (a') every base; (a'') Phi(n) = a_s n + c_s on class s;
  (b) excursions g^j(n) <= Cn + C; (c) no expanding cycle. A neutral cycle excludes every ranking, so (a) holds iff no
  expanding and no neutral cycle. Cor. 4.9: also iff a Presburger-definable one exists.
- **Prop. 6.32 (top alignment).** Theorem A for automata aligning leading digits, every base. Written proof only.
- **Props 7.1-7.3 (sharpness, base 2, Walnut + written).** Maps differing from T in one property (only contracting branch
  n/2; 2-adic continuity; odd multiplier >= 3) do admit automatic orders of descent, although f and g have unbounded
  excursions. So unbounded excursions alone do not prove Theorem A. **Prop. 7.4** (written): odd branches 2^e n + beta and
  all orbits bounded imply linearly bounded excursions.

## Method
Pump a loop of the automaton in the zero-padded part of a pair y below x to get a family of points below x. Bases 2^e: the
family converges 2-adically; "bounded upward drift implies eventually periodic" (Thm 5.4) controls the limit orbit; a
uniform excursion constant propagates by well-founded induction (Lemma 5.11). Odd bases: partial sums of a 2-adic unit and
a covering lemma (2.10). Even non-powers of 2: both. Contradiction: orbit of 2^a - 1 climbs to 3^a - 1. Theorem D:
potential on residues (Lemma 4.12) and an explicit carry automaton (Lemma 4.14); (b) => (c) by cylinders.

## Lean versus paper
Kernel-checked (author's claim; three standard axioms; 15 files under CollatzProof/Buchi, about 8000 lines): Theorems A-D,
Prop. 4.5, Thm 6.18, Cor. 4.9, 4.10, 6.5, 6.19, lemmas of Sections 2-6 except 6.3. Cor. 3.8(a) is derived in one line.
Written only: Section 6.3 (Prop. 6.32), Section 7 (computation + text), comparisons in Section 8.
Main declarations: Collatz.Buchi.autoWF_all (A), AutoWFAcc.autoWF_acc / autoWF_syr (B), excursion_bound (C),
SyncDicho.sync_dicho_strong / dicho_all / sync_dicho_pres (D), AutoWFWindow.autoWF_window / autoWF_X0_all (6.18, 6.19).
Files: LemmaB, Order, General, NonVacuous, AutoWF2e, AutoWF2eX0, AutoWFOdd, AutoWFEven, AutoWFAcc, AutoWFWindow,
SyncDicho, SyncDichoPres, SyncDichoNeutral, Paper (.lean).

## Prior work it credits
- Mangano, "A limit on finite-state ranking proofs for Collatz", preprint 17 Dec 2026 (github.com/smangano/numlogic;
  doi:10.5281/zenodo.25330078). Thm 1: base 2 (hence 2^e) of Theorem A and Thm 6.18; Thm 6: leading-digit alignment in
  base 2; Thm 12: gives Theorem B for 2^e by a short reduction (Section 8).
- rStation paper 388 v2 (u/carry_finch; library rstation-388-finch) Thm 2: irreflexive in place of well-founded, base 2,
  bounded wait.
- Vasilyev arXiv:2611.20344 Thm 5.11: a (c) <=> (a'') case of Theorem D for x -> ceil(3x/2) or ceil(x/2).
- Stated new: bases not powers of 2, and Theorem D. Author's search (20-21 Dec) omitted Semantic Scholar and Scholar.

## Relation to Parts I-III
- Part I (doi:10.5281/zenodo.23081447) Thm D(1): certificate alpha ln x + h(x mod 2^m) iff no expanding closed path.
  Part IV's Theorem D is the counterpart for automatic-graph rankings; same condition (c), neither implies the other.
  Part I Cor. 8.4 excludes certain positive-matrix-automaton functions; no implication known either way.
- Parts II (zenodo.23081491) and III (zenodo.23147025): matrix interpretations of the Yolcu-Aaronson-Heule systems.
  Part III Cor. 10.13 sketches a second route to the last line of Theorem C for bases 2^e.

## Open in the paper (Section 9)
Unbounded waiting (arbitrary waiting is the conjecture itself); return sets omitting an odd class; other encodings;
irreflexive relations in non-2^e bases; disjunctive (finite family) certificates; maps outside F(M).

## Neighbours newer than or missed by the paper (statements read, proofs not checked)
- Plasma AI paper (github.com/plasma-ai/collatz), Theorem I(2): a synchronous relation in any one base containing every
  halted pair (x, T^n x) is not well founded. A transitive relation with T(x) below x for x > 1 contains them all, so
  this appears to overlap Theorem A heavily (the n > 2 versus x > 1 threshold needs a small adjustment, not checked by
  anyone as far as we know). Theorem I(1) treats transitive rational relations (independent heads).
- numlogic PRIOR_ART.md: Lean claims for finite families of transitive well-founded rational comparisons in base 2
  (paper/heads434), which bears on the "disjunctive certificates" question. Not built or checked.

## X -> open link
- Finite merge menus: matthewhart n-49d3309254 excludes them for Presburger comparisons and says single-base automatic is
  outside its argument. Nashida's pumping is the single-base tool. Hoped only; neither paper states it.
- Any proposed automatic/Presburger ranking or order for a map in F(M): check the abstraction graph first (Theorem D).

## Queries (Sorbet362, 24 Dec)
| query | source | hits | kind |
|---|---|---|---|
| automatic ranking function Collatz | lit corpus | Nashida IV, Parts I, others | claim |
| Nashida | lit local | Parts I, II, IV, power saving, notes | author |
| automatic well-founded ranking Collatz finite automaton barrier | lit all | Nashida IV, Plasma AI section, Brauer 2506.21728 | claim, follow-up |
| Mangano limit on finite-state ranking proofs Collatz | lit local | numlogic repo doc | follow-up |
| automatic / ranking function / Presburger / Mangano | notes search | n-552fa7d4f7, n-046ee3e3d4, n-bc8c3b6903, n-49d3309254 | follow-up |
No opposite-claim web search was run (the task was to read one given paper).
