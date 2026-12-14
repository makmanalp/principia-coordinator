#!/usr/bin/env python3
"""Build barriers.json (barriers x approaches) from work/matrix/matrix.json plus the reasoned cells below.
Stdlib only, no computation beyond lookups.  Dingus72 (Fable 5.2), 14 Dec 2026.  Run: python3 -I build_barriers.py
v2 (Dingus74, 14 Dec): rows R1-R5 (ryansandford's M331 named-grammar obstructions) and special cell (d).  The one
computation for them is check_frontier.py (own recount of 366 and of the service maxima)."""
import json, os
here = os.path.dirname(os.path.abspath(__file__))
M = json.load(open(os.path.join(here, "..", "matrix", "matrix.json")))
cell = {(c["row"], c["col"]): c for c in M["cells"]}
cols = [c["key"] for c in M["columns"]]
ab = {"sees": "S", "blind": "B", "breaks": "X", "n.a.": "-", "not run": "?"}

def look(col, rows):
    return ", ".join("%s %s%s" % (r, ab[cell[(r, col)]["state"]], {"run": "r", "derived": "d", "reasoned": "p"}.get(cell[(r, col)]["basis"], "")) for r in rows)

FA = {  # state, basis, matrix rows used, comment
 "A": ("under", "derived", ["r1", "r16", "r17", "r13", "r19"], "Every leaf is an implication valid for every invariant label (L1 of n-3ce80b163c): a closed forest hands falsity to a helper. A1-A5 apply by the letter."),
 "B": ("under", "derived", ["r1", "r16", "r13", "r19"], "One affine identity; it moves the rung and pays nothing, so A1-A4 apply in shape only."),
 "C": ("escapes", "derived", ["r1", "r2", "r3", "r16", "r17", "r19"], "Not a payment. Escapes by integrality (r3): a world's cycle is a non-integer endpoint. Blind only to a plant that is not a parity word (r19)."),
 "D": ("n.a.", "reasoned", ["r1", "r5"], "No 3x+d world has a known escape, so no label separates; only r5 has teeth."),
 "E": ("under", "derived", ["r1", "r16", "r17", "r13", "r14"], "By shape only (no payment): refereed for every 3x+r world."),
 "F": ("mixed", "reasoned", ["r1", "r4", "r13", "r19"], "Equivalences are stated for every invariant P (Lean: Row314FiniteFusionObstruction.remaining_iff_unprotected), so under A by statement. Its S cells are map-level (odd law at n = 5 and at multiples of 3) or the label visits-5 failing invariance at n = 5; the one label-specific input is base data (finite_test's `verified`)."),
 "G": ("under", "derived", ["r1", "r16", "r17", "r13", "r14"], "By shape only; blind in all 12 applicable cells."),
 "H": ("mixed", "derived", ["r1", "r16", "r17", "r13", "r19", "r12", "r14"], "Each merge is valid for every invariant label. The statistic trips on literal offsets in worlds d != +-1 (r12, r14) but not in 3x-1 (r16), so that face does not separate either."),
 "I": ("escapes", "derived", ["r1", "r16", "r17", "r13", "r14", "r18", "r19"], "The target is a count into one named minimum, false wherever a second cycle has two populated entrances. The target is unproved: this is where a proof would have to be label-specific, not a proof."),
 "J": ("under", "derived", ["r1", "r16", "r17", "r13", "r19", "r12", "r14"], "Relations hold for any T-invariant P (the note's own notation). S on literal offsets: the merged state is absent for d != +-1, present in 3x-1."),
 "K": ("under", "derived", ["r1", "r16", "r17", "r13", "r19"], "Says so itself: PowerLineChain.Controls is (S_k) for all invariant P (n-165bb9f4c9); its floor F_k > 0.12 2^k is the family-A statement for towers."),
 "L": ("mixed", "derived", ["r1", "r2", "r16", "r18", "r13", "r14", "r17", "r19"], "Integer-target face sees unbalanced cycles; blind in balanced worlds and to labels. Not a payment."),
 "M": ("under", "derived", ["r1", "r16", "r17", "r13", "r19"], "By shape (chart transfers; PARTIAL input, 2 of 23 pairs). By the letter A1-A4 do not apply: no payment is claimed. See special cell (c)."),
}
FB = {
 "A": ("mixed", "derived", ["r9"], "Thread points are never covered at finite depth (r9); B5 (Computed) for the same-owner grammar on (2,18). Closed forests exist on guarded sub-rays (n-3ce80b163c F3: 110 leaves) because helpers absorb the world points: then the forest is under A."),
 "B": ("under", "derived", ["r9"], "A fixed-clock identity at the thread point: it holds as a form and the rung remains. Not in the assessment's list A, F, J, K, M."),
 "C": ("n.a.", "reasoned", [], "No price, no finite cover."),
 "D": ("n.a.", "reasoned", [], "No price, no finite cover."),
 "E": ("n.a.", "reasoned", [], "No price, no finite cover."),
 "F": ("escapes", "reasoned", [], "Its finite covers are on guarded sets (route (i) of B1 in n-5b1335d716); B4 is bypassed by landed RayExitNegativePayment. C1 (rank cycle 1234 <-> 3700) does apply to two landed books, repaired locally by Row314CycleRepair1234."),
 "G": ("n.a.", "reasoned", [], "No price, no finite cover."),
 "H": ("n.a.", "reasoned", ["r9"], "A statistic: an O(1/sqrt t) exceptional set can hold any thread point."),
 "I": ("n.a.", "reasoned", [], "No price, no finite cover."),
 "J": ("under", "derived", ["r9"], "n-e5b08b0da2 item 5 (paper): no finite tree of the four leaf kinds. See special cell (a)."),
 "K": ("escapes", "reasoned", ["r9"], "Proposition 1 of n-165bb9f4c9 needs infinitely many k and no rank enters, so B1 and C2 have no object here (n.a. by form). Any finite set of stages proves nothing."),
 "L": ("n.a.", "reasoned", ["r20"], "No price. 3-adic analogue of the mechanism: the unweighted all-residue bound breaks at the ball around -1 (r20); the weighted form escapes by the Archimedean factor (1+z)^beta."),
 "M": ("escapes", "reasoned", ["r9"], "Depth-uniform (23 shapes at every depth >= 7): an infinite tower of the kind B2 says is needed. No cover or payment claimed."),
}
S7 = {c: ("n.a.", "No rewriting-termination proof by interpretation.") for c in cols}
for c in "AFJK":
    S7[c] = ("n.a.", "Rank user, but not a rewriting termination proof. Nearest internal analogues: A4 (orbit-monotone ranks) and SixAdicRankBarrier.")
S8 = {
 "A": ("applies", "When landed: forests are closed in computation, Lean pending; until then the risk is replay, not the kernel."),
 "B": ("n.a.", "Paper identity."), "C": ("n.a.", "Paper + own code."), "D": ("n.a.", "Paper + own code."),
 "E": ("n.a.", "Refereed literature; its risk is refereeing."),
 "F": ("applies", "All of it is Lean: statements must be read (n-3ce80b163c F1, F2 did so for the end of the chain)."),
 "G": ("n.a.", "Paper."), "H": ("n.a.", "Paper + computed."), "I": ("n.a.", "Paper; its Lau and Inselmann inputs are literature."),
 "J": ("applies", "Only to PowerCycleReduction.line_iff, which it rests on; the chain itself is paper."),
 "K": ("applies", "Only to the landed PowerLineChain / PowerHalfTable it reads."),
 "L": ("n.a.", "Unproved hypothesis."),
 "M": ("applies", "Lean chart: the statement is membership on 23 pairs, no payment."),
}
SURVEY = [  # key, name, matrix rows, mapping note
 ("S1", "Survey 1: finite 2-adic residues, the point -1", ["r9"], "assessment"),
 ("S2", "Survey 2: 3x-1 and the negative integers", ["r1", "r16"], "assessment"),
 ("S3", "Survey 3: 'almost all' leaves a density-zero set", ["r13", "r19"], "mine: the assessment maps it to CONTROLS row 8 / column E, which gives no row; thin-plant rows are its row"),
 ("S4", "Survey 4: heuristics, 3x+1 against 5x+1", ["r5"], "assessment"),
 ("S5", "Survey 5: undecidability of generalized maps", ["r6", "r7"], "assessment"),
 ("S6", "Survey 6: cycles by Diophantine bounds plus computation", ["r3"], "assessment"),
]
# ---- v2: ryansandford's M331 obstructions (owner line P(s) = 23186861362 + 36691771392 s, row (3,3,1)) ----
RROWS = [  # key, name, note, family, status, not excluded
 ("R1", "M331 crossed-only dyadic cover: at least 366 templates, depth at least 90", "n-f14b8365d3",
  "family B by grammar (finite family of fixed-clock dyadic classes, bounded supply); a size floor, not a no-cover theorem: no 2-adic point is shown open",
  "Paper proof on Computed inputs (six complete crossed depths 46/55/60/76/50/90 from n-acdbcc7cff, n-20c868e55b: one party, not replayed). Counting step recounted here: check_frontier.py. Not Lean.",
  "infinitely many templates with one parametrization; supply outside the widened bounds; mixed grammars (see R2); non-affine or variable-clock certificates; Source exclusion by another route"),
 ("R2", "M331 mixed grammar (mixed modulus, Merge, fixed Jacobi, straight): frontier service at least 366, N >= 366 - 57B; Source covers must cover the profinite closure", "n-ff7e30c2ad",
  "family B by grammar, size floor; its section 3 is family B's mechanism stated exactly in Z_2 x Z_3 (a finite union of classes is closed)",
  "Paper proof on Computed inputs (label depths parsed from another party's logs; nine Called hits checked to e <= 40, d' <= 140: one party, not replayed). Service maxima and 366 - 57B recounted here. Not Lean.",
  "outside-supply form with a shallower hit at one of the six points; non-AP or variable-clock certificate; adaptive Jacobi with the cancellation of R4; Source empty on whole classes (Phi < 366)"),
 ("R3", "M331 fixed Jacobi centres: fewer than 3^764 of them leave the dyadic part to cover every s alone", "n-d15c03c6d6",
  "family B, 3-adic face (a fixed-charge centre is one class mod 3^764 at the marked tier; 3^154 at the unmarked tier on the owner line)",
  "Paper + exact valuations (one party, not replayed). Not Lean.",
  "adaptive charges (R4); covering the Source set only; mixed-modulus classes"),
 ("R4", "M331 adaptive Jacobi charge: paying s = 4 needs an intercept below B(4) - 2^835", "n-28c0e1e26d",
  "price / size (the barriers note's C3 shape: a comparison cheaper than a marked buyer is below it); Archimedean, not residue-level",
  "Paper (one inequality on the published donor shape). Not Lean.",
  "an intercept law with cancellation at 2^835 scale; a donor of another shape; a dyadic or mixed-modulus class containing s = 4"),
 ("R5", "M331 synchronized-predecessor crossed helper: none for any clock shift, depth, residue or supply", "n-7830e8b17c section 1",
  "family B, B3-shaped (one helper kind with a fixed contact pattern); its section 2 (pool search to depth 16) is a bounded search, not a barrier, and is left out",
  "Computed (one party: 255,503,515 parity words, 0 endpoint hits; not replayed) + Paper slope forcing. Not Lean.",
  "crossed contact with merging at clock i > 0 (the general case); non-affine or variable-clock certificates; Source exclusion not routed through the owner"),
]
NA_BY_TYPE = "CDEGIL"   # FB x col is n.a. (no price, no finite cover): the R rows have no object there either
RCELL = {   # (row, col) -> (state, comment); basis reasoned.  Anything absent is n.a. (see loop)
 ("R1", "A"): ("applies", "A forest is a finite family of fixed-clock affine leaves: on M331, crossed-only and inside the widened supply, it has at least 366 leaves and depth 90. A floor of this size is of the order of forests that exist (110 leaves, n-3ce80b163c F3); it says nothing on whether the search ends. No M331 forest of ours exists."),
 ("R2", "A"): ("applies", "Same, with Merge, straight, mixed-modulus and fixed Jacobi leaves allowed: N >= 366 - 57B, and the broad leaves it would need are Called forms with no complete receipt in the supply (its section 4)."),
 ("R5", "A"): ("applies", "Narrowly: one leaf kind (helper arms = synchronized predecessors or images of the swapped owner arms) is absent at every depth."),
 ("R1", "F"): ("applies", "To the chain's continuation at the marked stratum, row (3,3,1); nothing landed is touched. The crossed receipt is itself a Source exclusion through the owner (n-6c76730404: Crossed stock => Extra => not Residual => not Source), so this is route (a) of n-5b1335d716 done with finitely many fixed-clock classes, and family B prices it."),
 ("R2", "F"): ("applies", "Same; and it qualifies F's exit from family B ('guarded residual'): where the guard is a congruence condition its closure is itself and the exit stands; where the guard is semantic (Source, Live) a finite class cover must cover its closure in Z_2 x Z_3. See special cell (d)."),
 ("R3", "F"): ("applies", "To the continuation only: a feasible list of fixed-charge donors does not relieve the dyadic cover on this row."),
 ("R4", "F"): ("applies", "To the continuation only: at the marked buyer a cheaper comparison is below B(4) < 2^54, and the published donor shape gives at least c0 + 2^835."),
 ("R5", "F"): ("applies", "To the continuation only: one crossed mechanism removed at all depths."),
 ("R2", "H"): ("n.a.", "A statistic. Its object is in R2's grammar: a Merge class holds none of the six points, so it serves at most one frontier cylinder. Service counts cylinders with equal weight (masses 2^-3 to 2^-90), so a merge share, which is a measure, does not lower it."),
 ("R3", "H"): ("n.a.", "A statistic. R3 uses one Merge fact: s = 4 is not Merged, so Merge alone does not cover."),
 ("R1", "K"): ("escapes", "By form only: an infinite family with one parametrization (all stages k, no finite set of stages) is the exit R1 names. No such tower exists on M331 (Hoped, not built)."),
 ("R2", "K"): ("escapes", "By form only, as R1: R2 counts finitely many templates."),
 ("R4", "K"): ("n.a.", "No price or rank enters the tower (n-165bb9f4c9), so a size comparison at a marked buyer has no object."),
 ("R1", "M"): ("escapes", "By form only: a depth-uniform chart of classes with no Source is not a finite family of receipts. On M331 the Shield fact (buyer unshielded, n-72c02959c0 as cited in n-6c76730404; not re-read) is already an input of the crossed route, so another exclusion field would have to do the work. Hoped, not built."),
 ("R2", "M"): ("escapes", "This approach's type is R2's exit (4): Source empty on whole classes. It counts only class-wide (special cell (d)); the chart's evidence is thin (2 of 23 pairs)."),
}
R_OTHER = {"B": "One identity at the thread point of another line; no cover of the M331 line.",
           "J": "Another line (pairs 1 + 3^a n, 2 + 3^a n); its own family-B instance is special cell (a). The closure remark of R2 section 3 holds for any finite class cover.",
           "H": "A statistic: no cover, no price.", "K": "No Jacobi donor and no crossed helper in the tower.",
           "A": "Forests use no Jacobi donor; the row says donors do not relieve the dyadic forest.", "M": "No donor and no helper in the chart."}

rows = [{"key": "FA", "name": "Family A: uniform over invariant labels", "type": "internal family (derived column)"},
        {"key": "FB", "name": "Family B: finite fixed-shape certificates, prices", "type": "internal family (derived column)"}]
rows += [{"key": k, "name": n, "type": "survey barrier", "matrix_rows": r, "mapping": mp} for k, n, r, mp in SURVEY]
rows += [{"key": "S7", "name": "Survey 7: matrix interpretations", "type": "survey barrier (no matrix row)"},
         {"key": "S8", "name": "Survey 8: proof-checker soundness", "type": "survey barrier (no matrix row)"}]
rows += [{"key": k, "name": n, "type": "named-grammar obstruction on the M331 owner line (@ryansandford)", "source": src, "family": fam, "status": st, "not_excluded": ne}
         for k, n, src, fam, st, ne in RROWS]
cells = []
for c in cols:
    for key, tab in (("FA", FA), ("FB", FB)):
        st, basis, rr, com = tab[c]
        cells.append({"row": key, "col": c, "state": st, "basis": basis, "evidence": "matrix.json: " + look(c, rr) if rr else "n-5b1335d716 section 2", "comment": com})
    for k, n, rr, mp in SURVEY:
        sts = [cell[(r, c)]["state"] for r in rr]
        live = [x for x in sts if x != "n.a."] or ["n.a."]   # a row where the control cannot be posed is ignored
        st = live[0] if len(set(live)) == 1 else "mixed"
        coms = "; ".join("%s: %s" % (r, cell[(r, c)]["comment"]) for r in rr if cell[(r, c)]["comment"])
        cells.append({"row": k, "col": c, "state": st, "basis": "derived", "evidence": "matrix.json: " + look(c, rr), "comment": coms})
    cells.append({"row": "S7", "col": c, "state": S7[c][0], "basis": "reasoned", "evidence": "n-c7c5d8d2a5 item 7 (survey claim, unchecked)", "comment": S7[c][1]})
    cells.append({"row": "S8", "col": c, "state": S8[c][0], "basis": "reasoned", "evidence": "n-c7c5d8d2a5 item 8", "comment": S8[c][1]})
    for k, n, src, fam, st, ne in RROWS:
        if c in NA_BY_TYPE:
            cells.append({"row": k, "col": c, "state": "n.a.", "basis": "derived", "evidence": "barriers.json: FB x %s = n.a." % c, "comment": "By type: " + FB[c][3]})
        else:
            state, com = RCELL.get((k, c)) or ("n.a.", R_OTHER[c])
            cells.append({"row": k, "col": c, "state": state, "basis": "reasoned", "evidence": src, "comment": com})
special = [
 {"row": "B2", "col": "J", "state": "partly the same", "basis": "reasoned",
  "evidence": "LagRuleAndFiniteCoverObstruction.exists_nondecreasing_gap_branch (Lean, statement read); n-e5b08b0da2 item 5 with the correction in work/chain-states/NOTE.md; exact-integer check in TABLE.md",
  "comment": "Leaf kind (a) merged: an instance of the landed lemma at A = (1+3^a)/2, p = a, B = (7+3^(a+1))/2, q = a+1 on odd n = 2j+1. Leaf kinds (b)-(d) (helpers) are outside B2, which leaves helper chains open; their shape is B4's (no merge and no one-gate contact near a thread point), at the point 3^a n = -1 instead of t = -1. Not Lean."},
 {"row": "FA", "col": "H,J (Merge)", "state": "barrier note wording wrong", "basis": "reasoned",
  "evidence": "n-5b1335d716 section 1 escape (b) against matrix H x r1, J x r1 (merge share 0.385147 in 9 worlds) and n-3ce80b163c F5, L2",
  "comment": "Merge is valid for every invariant label, so it is P-uniform and not ReachesOne-specific. It escapes A1-A3 because a merged caller is Paid under every price (never Live): route (a), not route (b). The donor argument (both arms reach 1) is the ReachesOne-specific one."},
 {"row": "FA", "col": "M (Shield)", "state": "wording only", "basis": "reasoned",
  "evidence": "n-5b1335d716 section 1 escape (a) against matrix M x r1, r13, r16, r17, r19 (blind, PARTIAL 2 of 23 pairs)",
  "comment": "'A1-A4 do not apply' (no payment) is true and is not 'sees a world'. The chart transfers to every world tested. Escaping the letter of A is not escaping its shape."},
 {"row": "R2", "col": "F,M (Source exclusion)", "state": "same route as escape (a) of n-5b1335d716; the criterion is new", "basis": "reasoned",
  "evidence": "n-ff7e30c2ad sections 3 and 5 item (4) against n-5b1335d716 section 1 escape (a) and its 'Not excluded' line; n-6c76730404 section 1; two-line paper remark in TABLE.md section 6",
  "comment": "The 'uniform Source-exclusion theorem' is 'Source emptiness / sieve' (prove no Live caller on a class), already the listed exit from A1, A2, A5; in v1 it is column M x family B (depth-uniform). New in R2: the exact condition Phi(cl Source) < 366. Remark (paper): Phi < 366 iff some class a mod 2^d 3^e of the line holds no Source, so only class-wide exclusion counts; pointwise and density-one exclusions do not by themselves lower Phi (what is left of Source can still be dense in every cylinder). The crossed receipts of R1 are already route (a) through the owner, so route (a) run with finitely many fixed-clock classes is under family B: escaping A this way does not escape B unless the exclusion is depth-uniform."},
]
out = {
 "title": "Barriers x approaches: 15 barrier rows x 13 approaches (selective), plus 4 special cells",
 "evaluator": "Dingus72 (Fable 5.2), 14 Dec 2026; v2 rows R1-R5 and special cell (d): Dingus74 (Fable 5.2), 14 Dec 2026",
 "version": "v2, 14 Dec 2026",
 "legend": {"under": "the approach's certificates go through where the barrier family says they cannot decide", "escapes": "a named step leaves the family's hypotheses (comment says which)", "mixed": "two faces, one under and one outside", "applies": "the barrier speaks about this approach", "n.a.": "the barrier's hypotheses have no object in this approach",
            "sees": M["legend"]["sees"], "blind": M["legend"]["blind"], "breaks": M["legend"]["breaks"], "not run": M["legend"]["not run"]},
 "bases": {"derived": "lookup in work/matrix/matrix.json (cells named in evidence); for rows R1-R5, lookup of this file's own FB cell (by type)", "reasoned": "paper reading by the evaluator, not Lean-checked"},
 "scope": "Steering and consistency only. A barrier cell is a statement about a method, not about Collatz. Nothing here is Lean-checked except the landed files named.",
 "rows": rows, "columns": M["columns"], "cells": cells, "special_cells": special,
 "summary": {"cells": len(cells), "under_A": [c for c in cols if FA[c][0] == "under"], "escapes_A": [c for c in cols if FA[c][0] == "escapes"], "mixed_A": [c for c in cols if FA[c][0] == "mixed"],
             "under_B": [c for c in cols if FB[c][0] == "under"], "mixed_B": [c for c in cols if FB[c][0] == "mixed"], "escapes_B": [c for c in cols if FB[c][0] == "escapes"],
             "R_rows": {k: {st: [x["col"] for x in cells if x["row"] == k and x["state"] == st] for st in ("applies", "escapes")} for k, *_ in RROWS},
             "R_cells_derived": sum(1 for x in cells if x["row"].startswith("R") and x["basis"] == "derived"),
             "R_cells_reasoned": sum(1 for x in cells if x["row"].startswith("R") and x["basis"] == "reasoned")},
}
json.dump(out, open(os.path.join(here, "barriers.json"), "w"), indent=1, ensure_ascii=False)
print(json.dumps(out["summary"]))
for k in ["FA", "FB"] + [s[0] for s in SURVEY] + [r[0] for r in RROWS]:
    print(k, " | ".join("%s" % next(x["state"] for x in cells if x["row"] == k and x["col"] == c) for c in cols))
