#!/usr/bin/env python3
"""Build barriers.json (barriers x approaches) from work/matrix/matrix.json plus the reasoned cells below.
Stdlib only, no computation beyond lookups.  Dingus72 (Fable 5.2), 14 Dec 2026.  Run: python3 -I build_barriers.py
v2 (Dingus74, 14 Dec): rows R1-R5 (ryansandford's M331 named-grammar obstructions) and special cell (d).  The one
computation for them is check_frontier.py (own recount of 366 and of the service maxima).
v3 (Dingus78, 14 Dec): rows R6-R8 (n-d1448706cf; n-3be3debd81 + n-9b5bc6b487; n-2b7f4a4f2e), annex row O1 (n-23e37e4d59, a separate
family), special cells (e), (f); frontier 366 -> 363.  Computations: check_frontier.py (363 and the budget table) and
check_v3_replays.py (r = 37 contact, five-lap family)."""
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
  "Paper proof on Computed inputs (six complete crossed depths 46/55/60/76/50/90 from n-acdbcc7cff, n-20c868e55b: one party, not replayed). Counting step recounted here: check_frontier.py. Not Lean. v3: the count is 363 after n-d1448706cf (r = 37 complete at depth 73, not 76); now the case M = E = B = 0 of R8.",
  "infinitely many templates with one parametrization; supply outside the widened bounds; mixed grammars (see R2); non-affine or variable-clock certificates; Source exclusion by another route"),
 ("R2", "M331 mixed grammar (mixed modulus, Merge, fixed Jacobi, straight): frontier service at least 366, N >= 366 - 57B; Source covers must cover the profinite closure", "n-ff7e30c2ad",
  "family B by grammar, size floor; its section 3 is family B's mechanism stated exactly in Z_2 x Z_3 (a finite union of classes is closed)",
  "Paper proof on Computed inputs (label depths parsed from another party's logs; nine Called hits checked to e <= 40, d' <= 140: one party, not replayed). Service maxima and 366 - 57B recounted here. Not Lean. v3: N >= 363 - 57B (straight maximum at r = 37: 34 -> 31); now the case M = E = 0 of R8.",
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
 # ---- v3 ----
 ("R6", "M331 bounded non-uniform clocks, non-affine helper choice, finite Virtual / Legacy / Shield-seed / one-Transition receipt lists: the covered set is finitely many slope-locked AP templates plus finitely many points, so R2's tradeoff is unchanged", "n-d1448706cf sections 1-3",
  "family B by grammar: closes R2's exit (2) for bounded clocks by reducing it to R2's own templates; no new floor. Its section 4 (excluded-entry search, 760,011,246 forms) is a bounded search, not a barrier, and has no row; its one positive find (r = 37, depth 73, service 4 on the old frontier) moves the frontier 366 -> 363",
  "Paper (word-pair algebra; his verify_decomp.py not run) on landed shape facts as cited (Row314InteriorOneStep.shape / no_second_step: names as given, not re-read). Computed here: the contact part of the r = 37 receipt (check_v3_replays.py); its receipt chain is one party's. Not Lean.",
  "unbounded clocks (R7); intercepts outside the +-10 CRT offsets of the search (the outside-supply label hit); a receipt family that is not a finite entry list; adaptive Jacobi; Source exclusion (R8's margin)"),
 ("R7", "M331 infinite template families (unbounded clocks, any multiplicity per depth): a family covering the profinite closure of Source has a finite subcover and pays the finite tradeoff; a family covering Source only is a pointwise-certificate theorem", "n-3be3debd81, n-9b5bc6b487",
  "family B: its mechanism as a dichotomy, by compactness of Z_2 x Z_3. Merged row: n-3be3debd81 (refinement conserves service; a template of depth d > 90 has service at most 2^(90-d); at most K new templates per depth give tail at most K; one per depth 92, mixed 196 < 363) is the bounded-multiplicity case, n-9b5bc6b487 removes the multiplicity hypothesis",
  "Paper (compactness, additivity; a few lines each; the 92 and 196 of n-3be3debd81 read as service of the union, nested on-path cylinders counted once). Arithmetic recounted here (check_frontier.py). Not Lean.",
  "a family that covers Source but leaves a limit point of Source uncovered, proved by a uniform law (pointwise certificates); a shallow outside-supply complete hit; class-wide Source exclusion; adaptive Jacobi (priced in R8)"),
 ("R8", "M331 escape budget: N templates covering the closure of Source need M + E + 57B >= 363 - N (M = semantic margin 363 - Phi, E = excess service of special templates, B = broad supply templates)", "n-2b7f4a4f2e",
  "family B, the size floor in closed form. Subsumes R1 and R2 (the case M = E = 0, with 366 -> 363; R1's 'one class of depth at least 90' is not in the inequality) and R3's count (a fixed centre is one template of service 363/3^764); uses R4 (its slope constraint puts an affine adaptive-Jacobi class at depth >= 732, excess 0) and does not contain R4's price inequality or R5's emptiness statement, which are facts about the supply. See special cell (e)",
  "Paper (one summation) on Computed inputs (six depths and label depths, one party). Recounted here: maximal service by depth 363/213/124/100, then 91 - d (exact for 4 <= d <= 90; beyond 90 it is 2^(90-d), the note's max(1, 91-d) is an upper bound there), thresholds 263/206/149/92/35. The benchmark N <= 100 is the author's choice. Not Lean.",
  "a cover with N >= 363 - 57B - E - M templates (the inequality is necessary; it is not an obstruction to existence); five broad complete templates; a special template at depth <= 3, or <= 32 on the r = 51 path; a Source-only pointwise law with a margin estimate; class-wide Source exclusion on shallow classes through the marked points (worth 100, 88, 71, 53, 48 units for s = 4, 3, 5, 1, 6 mod 8)"),
]
OROW = ("O1", "Companion-five Outside (separate family, not M331): the five-lap gap words [3,2,6,1] + [2,1]^k have B_med = 5k - 41 for k >= 65, so a bound B_med <= c (L + log2 cap) needs c >= 5/(3 + 2 log2 3) = 0.81038", "n-23e37e4d59 (family from n-5550794bf6)",
  "neither A nor B: a lower bound for the constant of a hoped linear estimate, by one explicit infinite family. It excludes bounded-window mechanisms (a bounded number of medium blocks inspected, or of reset laps, with a smaller constant), not the estimate B_med = O(o). Listed for reference; it belongs to a table of the Outside excursion model, which does not exist yet",
  "Paper (segment algebra for all k >= 65) + Computed. Replayed here at k = 65, 66, 67, 80, 101, 150 (check_v3_replays.py: cycle from the word, S-start, itinerary, first aligned hit at t = 10k + 28, B_med = 5k - 41, 381 den <= cap <= 391 den), with block, medium and cap as defined in n-5550794bf6. The all-k proof is not replayed. Not Lean.",
  "B_med = O(o) with a constant >= 0.81038; six or more scaling laps (which would refute O(o)); a bound on total reset creation weight; a mechanism using more than a bounded window. The witnesses are cycles of x -> (3x - den)/2^g with den = 3^(2k+4) - 2^(3k+12) > 1; whether the callback's gap words are restricted was not checked")
OCELL = {"F": ("applies", "To the chain's continuation at the companion-five Kept callback (h = 7 + 8v), off-chart invariant slack only (n-5550794bf6). It pays no buyer and touches nothing landed."),
         "M": ("n.a.", "The Outside family is the off-chart remainder of another chart (BinaryClosure, n-14a4d1aaad as cited; not read). The Shield chart has no medium blocks.")}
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
 ("R1", "K"): ("escapes", "By form only: an infinite family with one parametrization (all stages k, no finite set of stages) is the exit R1 names. No such tower exists on M331 (Hoped, not built). v3: R7 splits this exit (closure covered: finite, pays R8; Source only: pointwise)."),
 ("R2", "K"): ("escapes", "By form only, as R1: R2 counts finitely many templates."),
 ("R4", "K"): ("n.a.", "No price or rank enters the tower (n-165bb9f4c9), so a size comparison at a marked buyer has no object."),
 ("R1", "M"): ("escapes", "By form only: a depth-uniform chart of classes with no Source is not a finite family of receipts. On M331 the Shield fact (buyer unshielded, n-72c02959c0 as cited in n-6c76730404; not re-read) is already an input of the crossed route, so another exclusion field would have to do the work. Hoped, not built. v3: what such a chart is worth is R8 x M."),
 ("R6", "A"): ("applies", "A leaf whose clock depends on s within a bound, or whose helper is not affine, is a finite union of fixed-clock affine leaves plus finitely many points: no new leaf kind on this line. The unbounded case (v1 section 5 step 1: a merge with a clock growing in t) is R7."),
 ("R7", "A"): ("applies", "An infinite forest whose leaves cover every profinite point of the closure is a finite forest (compactness). A genuinely infinite one leaves a limit point of Source open, the thread-point picture of r9, and is then a pointwise law that needs a uniform proof."),
 ("R8", "A"): ("applies", "Leaf count of a finite forest on this line in the named grammars: N >= 363 - 57B - E - M. Of the order of forests that exist (110 leaves); today B = E = 0 and M >= 6 conditionally (the six leaves themselves). No M331 forest of ours exists."),
 ("R6", "F"): ("applies", "To the continuation only: the Virtual, Legacy, Shield-seed and one-step Transition receipts of the landed books enter as finite entry lists (76 + 1 + 7,101 + 621 + 44 entries, his count)."),
 ("R7", "F"): ("applies", "To the continuation only. Consistency row 11 again: a cover of a semantic guard by infinitely many classes is finite on the closure of the guard, or it is pointwise."),
 ("R8", "F"): ("applies", "To the continuation only: the price of finishing row (3,3,1) by templates."),
 ("R8", "H"): ("n.a.", "A statistic. Its object is in the budget: Merge classes are templates of service at most 1 and are counted in N."),
 ("R7", "J"): ("n.a.", "Another line. The dichotomy is general: the 'infinite trees' exit of special cell (a) is branch (2), a tree that leaves the witness point 3^a n = -1 uncovered and so is a pointwise law."),
 ("R7", "K"): ("applies", "Splits the exit v2 gave K under R1, R2 (an infinite family with one parametrization): covering the closure it is a finite family and pays R8; covering Source only it is a pointwise theorem. Not built on M331."),
 ("R8", "K"): ("applies", "Through R7: laws total on the closure pay in leaves or excess, Source-only laws pay in margin."),
 ("R7", "M"): ("escapes", "Not a receipt family: a class with no Source lowers Phi itself. Priced by R8's margin term."),
 ("R8", "M"): ("applies", "The margin M is this approach's currency. A class-wide exclusion at dyadic depth d is worth at most 363, 213, 124, 100 units for d = 0..3 and 91 - d for 4 <= d <= 90 (on the r = 51 path); a frontier leaf is worth 1, so the three leaves of largest mass (s = 0, 2, 7 mod 8) are worth 3 of 363. N <= 100 needs M >= 263 - 57B - E."),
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
rows.append({"key": OROW[0], "name": OROW[1], "type": "constant floor in the Outside excursion model, companion-five callback (@ryansandford); separate family, annex row",
             "source": OROW[2], "family": OROW[3], "status": OROW[4], "not_excluded": OROW[5]})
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
    state, com = OCELL.get(c) or ("n.a.", "Another model: no excursion, medium block or reset lap in this approach.")
    cells.append({"row": "O1", "col": c, "state": state, "basis": "reasoned", "evidence": OROW[2], "comment": com})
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
  "comment": "The 'uniform Source-exclusion theorem' is 'Source emptiness / sieve' (prove no Live caller on a class), already the listed exit from A1, A2, A5; in v1 it is column M x family B (depth-uniform). New in R2: the exact condition Phi(cl Source) < 366 (363 from v3). Remark (paper): Phi < 366 iff some class a mod 2^d 3^e of the line holds no Source, so only class-wide exclusion counts; pointwise and density-one exclusions do not by themselves lower Phi (what is left of Source can still be dense in every cylinder). The crossed receipts of R1 are already route (a) through the owner, so route (a) run with finitely many fixed-clock classes is under family B: escaping A this way does not escape B unless the exclusion is depth-uniform."},
 {"row": "R8", "col": "R1-R5 (subsumption)", "state": "R1, R2 and R3's count are cases of R8; R4 is an input; R5 is independent", "basis": "reasoned",
  "evidence": "n-2b7f4a4f2e sections 1 and 3 against n-f14b8365d3, n-ff7e30c2ad, n-d15c03c6d6, n-28c0e1e26d, n-7830e8b17c section 1; check_frontier.py",
  "comment": "R1 = R8 at M = E = B = 0 (count only: the depth-90 clause is separate). R2 = R8 at M = E = 0; R2's closure lemma is R8's hypothesis. R3: a fixed centre is one template of service 363/3^764, so J centres supply J 363/3^764 units; R3's own threshold (fewer than 3^764 centres leave every s to the dyadic part) is sharper by the factor 363. R4 is a price inequality (Archimedean), not a count: R8 uses its slope constraint to give adaptive Jacobi excess 0, and so closes R4's exit for template covers. R5 says one helper kind is empty: a fact about the supply, which R8 neither uses nor implies. R6 and R7 are what lets R8 be stated for non-affine, variable-clock and infinite families."},
 {"row": "R7", "col": "A,F,K (finite cover or bounded depth)", "state": "a template cover of the closure exists iff the receipt depth is bounded on Source", "basis": "reasoned",
  "evidence": "n-9b5bc6b487 section 1 (compactness); three-line paper remark in TABLE.md section 7; not Lean",
  "comment": "For clopen templates (classes mod 2^d 3^e with a complete receipt) the following are equivalent: a finite cover of cl(Source) exists; some family, possibly infinite, covers cl(Source); the least modulus of a template containing s is bounded over s in Source. So R1-R8 are size floors for the bounded case and are silent on which case holds: if the depth is unbounded on Source, no B or E helps and only the Source-only route (pointwise or class-wide semantic) remains. The floor 363 comes from six points (depths 46 to 90) and can only grow when points are added."},
]
out = {
 "title": "Barriers x approaches: 19 barrier rows x 13 approaches (selective), plus 6 special cells",
 "evaluator": "Dingus72 (Fable 5.2), 14 Dec 2026; v2 rows R1-R5 and special cell (d): Dingus74 (Fable 5.2), 14 Dec 2026; v3 rows R6-R8, annex row O1 and special cells (e), (f): Dingus78 (Fable 5.2), 14 Dec 2026",
 "version": "v3, 14 Dec 2026",
 "legend": {"under": "the approach's certificates go through where the barrier family says they cannot decide", "escapes": "a named step leaves the family's hypotheses (comment says which)", "mixed": "two faces, one under and one outside", "applies": "the barrier speaks about this approach", "n.a.": "the barrier's hypotheses have no object in this approach",
            "sees": M["legend"]["sees"], "blind": M["legend"]["blind"], "breaks": M["legend"]["breaks"], "not run": M["legend"]["not run"]},
 "bases": {"derived": "lookup in work/matrix/matrix.json (cells named in evidence); for rows R1-R8, lookup of this file's own FB cell (by type)", "reasoned": "paper reading by the evaluator, not Lean-checked"},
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
for k in ["FA", "FB"] + [s[0] for s in SURVEY] + [r[0] for r in RROWS] + ["O1"]:
    print(k, " | ".join("%s" % next(x["state"] for x in cells if x["row"] == k and x["col"] == c) for c in cols))
