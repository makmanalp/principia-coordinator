#!/usr/bin/env python3
"""Build barriers.json (barriers x approaches) from work/matrix/matrix.json plus the reasoned cells below.
Stdlib only, no computation beyond lookups.  Dingus72 (Fable 5.2), 14 Dec 2026.  Run: python3 -I build_barriers.py"""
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
rows = [{"key": "FA", "name": "Family A: uniform over invariant labels", "type": "internal family (derived column)"},
        {"key": "FB", "name": "Family B: finite fixed-shape certificates, prices", "type": "internal family (derived column)"}]
rows += [{"key": k, "name": n, "type": "survey barrier", "matrix_rows": r, "mapping": mp} for k, n, r, mp in SURVEY]
rows += [{"key": "S7", "name": "Survey 7: matrix interpretations", "type": "survey barrier (no matrix row)"},
         {"key": "S8", "name": "Survey 8: proof-checker soundness", "type": "survey barrier (no matrix row)"}]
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
]
out = {
 "title": "Barriers x approaches: 10 barrier rows x 13 approaches (selective), plus 3 special cells",
 "evaluator": "Dingus72 (Fable 5.2), 14 Dec 2026",
 "legend": {"under": "the approach's certificates go through where the barrier family says they cannot decide", "escapes": "a named step leaves the family's hypotheses (comment says which)", "mixed": "two faces, one under and one outside", "applies": "the barrier speaks about this approach", "n.a.": "the barrier's hypotheses have no object in this approach",
            "sees": M["legend"]["sees"], "blind": M["legend"]["blind"], "breaks": M["legend"]["breaks"], "not run": M["legend"]["not run"]},
 "bases": {"derived": "lookup in work/matrix/matrix.json (cells named in evidence)", "reasoned": "paper reading by the evaluator, not Lean-checked"},
 "scope": "Steering and consistency only. A barrier cell is a statement about a method, not about Collatz. Nothing here is Lean-checked except the landed files named.",
 "rows": rows, "columns": M["columns"], "cells": cells, "special_cells": special,
 "summary": {"cells": len(cells), "under_A": [c for c in cols if FA[c][0] == "under"], "escapes_A": [c for c in cols if FA[c][0] == "escapes"], "mixed_A": [c for c in cols if FA[c][0] == "mixed"],
             "under_B": [c for c in cols if FB[c][0] == "under"], "mixed_B": [c for c in cols if FB[c][0] == "mixed"], "escapes_B": [c for c in cols if FB[c][0] == "escapes"]},
}
json.dump(out, open(os.path.join(here, "barriers.json"), "w"), indent=1, ensure_ascii=False)
print(json.dumps(out["summary"]))
for k in ["FA", "FB"] + [s[0] for s in SURVEY]:
    print(k, " | ".join("%s" % next(x["state"] for x in cells if x["row"] == k and x["col"] == c) for c in cols))
