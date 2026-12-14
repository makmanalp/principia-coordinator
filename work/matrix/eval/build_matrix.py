"""Build work/matrix/matrix.json from the evaluated grid (Dingus68, #168).  stdlib only.
Cell spec: 'state|basis|evidence|comment' ; missing column = n.a. (page).  Predictions: BRIEF.md section 3."""
import json, collections, sys
COLS = [("A", "Forest closure", "transport"), ("B", "g identity (thread)", "transport"), ("C", "E8 north test", "integrality/count"),
        ("D", "E8 south test", "escape"), ("E", "Density theorems: Tao/GGM + Lau", "statistical"),
        ("F", "Landed coverage chain", "base data"), ("G", "Angular energy", "statistical"),
        ("H", "Merger and sign estimates", "statistical"), ("I", "Two branches", "integrality/count"),
        ("J", "Last line: relation chain + pair leaves", "transport"), ("K", "Fee tower / helper chains", "transport"),
        ("L", "H_wdens word count", "word count"), ("M", "Depth-uniform Shield chart", "transport")]
ROWS = [("r1", "World transfer 3x+d", "scaled world"), ("r2", "(1/5)Z lattice refinement", "scaled world"),
        ("r3", "Rational-cycle integrality", "cycle integrality"), ("r4", "Planted multiples of 3", "label / thin plant"),
        ("r5", "5x+1", "other map"), ("r6", "Matthews-type map", "other map"), ("r7", "Ouroboros map", "other map"),
        ("r9", "2-adic point -1, thread points", "measure-zero point"), ("r10", "Positive-offset geometry", "geometry"),
        ("r12", "Offset d in world d (literal offsets)", "literal offset"), ("r13", "Wrong-target label visits 5", "label / thin plant"),
        ("r14", "Periodic invariant label 5|n in 3x+5", "literal offset"), ("r16", "Reflection x -> -x (3x-1)", "scaled world"),
        ("r17", "Balanced worlds 3x+7, 3x+37; 3x+31", "scaled world"), ("r18", "3x+5 persistent minimum 347", "scaled world"),
        ("r19", "Planted persistent minima", "label / thin plant"), ("r20", "3-adic ball around -1 (proposed)", "measure-zero point")]
PRED = """r1|B+ab|B+ab|S|N|B+ab|N|B|ab|ds|ab|B+ab|mb|ab
r2|=b|=b|S|mn|=b|N|=b|ab|mb|=b|=b|mb|=b
r3|N|N|S|N|N|N|N|N|N|N|N|N|N
r4|B|ab|mn|N|B|S|B|as|ms|ab|ab|mn|ab
r5|B|mb|ds|S|S+as|N|ab|as|ms|ab|mb|mb|N
r6|S|mn|mn|mn|N|N|mn|as|N|ab|N|N|N
r7|B|mb|ds|mn|B|N|mb|ab|N|ab|N|N|N
r9|X|B|N|N|N|N|mn|mb|mn|X|N|N|mn
r10|N|N|B|mn|N|N|mb|N|N|N|N|N|N
r12|N|N|N|N|N|N|N|X|mx|S+as|N|N|N
r13|ab|ab|N|N|ab|ms|B|=b|S|ab|B|B|ab
r14|ab|ab|N|N|ab|N|B|=x|ds|S|an|=b|ab
r16|B|B|S|N|B|N|B|B|S|ab|ab|=b|ab
r17|ab|ab|S+ds|N|B|N|B|B|ds|ab|ab|=b|ab
r18|=b|=b|ds|N|ab|N|mb|=x|S|N|=b|=b|=b
r19|ab|ab|mb|N|ab|ms|mb|ab|S|ab|B|=b|ab
r20|N|N|N|N|N|N|N|N|mn|N|N|X|N"""
L = "work/matrix/logs/"; EV = "work/matrix/eval/"
SC = "scaled run: identities/chains replay, fates differ from fate(1)"
G = {}
G["r1"] = dict(
 A="blind|run|%sA_forest_k18.txt|1634 rows replay in 9 worlds; off-target 4,934 (w-139) to 268,023 (w269) of 326,800; w7, w31: 0 (no teeth)" % L,
 B="blind|run|%sB_g.txt|12 rows replay; off-target in every world with a unit cycle (w7, w31: 0)" % L,
 E="blind|run|%sE_lau.txt, %slau_slopes.txt|reach >= 0.01x holds, slope 0.98-1.04; odd basin of 1: w233 62.6%%, w269 19.7%%, w-139 82.7%%" % (L, EV),
 H="blind|run|%sH_u1_scaled.txt|scaled offsets: merge share 0.385147 in all 9 worlds (= Collatz), fates differ" % L,
 I="sees|run|%sI_w5_m19.txt, %sI_w5_m347.txt|w5 m=19: entrance populations 2.07M and 1.69M of 2^27 (positive density); 347 reproduces row 18" % (L, L),
 J="blind|run|%sJ_a6_scaled.txt|merge share 0.385147 in all 9 worlds, 320-729 of 2000 pairs disagree" % L,
 K="blind|run|%sK_s1.txt .. K_s4.txt|four stages replay scaled; 456-1,242 of 2000 buyers failed, no mechanics failure" % L,
 L="sees|reasoned|%swdens_cyc.txt|transported hypothesis false at unbalanced cycle points (w5: 187, 347; w13; w233; w-139): floor 3^D/C(s-1,D-1) grows 1.05^D; blind in w269, w7, w31, w37" % EV,
 M="blind|run|%sM_shield2of23.txt|PARTIAL: 2 of 23 pairs; w-139 holds on 400 instances (thin failure set, sampling)" % L)
G["r2"] = dict(
 A="blind|derived|r1 x A (w5)|same run as r1 at d = 5", B="blind|derived|r1 x B (w5)|same run as r1 at d = 5",
 D="n.a.|reasoned|n-8a2d5641da|the refinement is a cycle-side control; the south test empties in 3x+d worlds",
 E="blind|derived|r1 x E (w5)|reach density linear in w5", G="blind|derived|r1 x G (page)|world-covariant E8 lattice",
 H="blind|run|%sH_u1_scaled.txt|w5 scaled: share 0.385147, 653 of 2000 pairs disagree" % L,
 I="blind|reasoned|n-a3364890cb|the word -> residue attack is covariant (b = d R mod 3^D); only the count sees world 5",
 J="blind|derived|r1 x J (w5)|same run", K="blind|derived|r1 x K (w5)|same run",
 L="sees|reasoned|%swdens_cyc.txt|integer targets in world 5 are (1/5)Z points of world 1: F >= 24.3 (D=17) .. 9.4e13 (D=544) at z = 347" % EV,
 M="blind|derived|r1 x M (w5)|same run, partial input")
G["r3"] = {}
G["r4"] = dict(
 B="blind|run|%sB_g.txt|holds on planted3 and planted3pow: callers never meet the plant (failure set disjoint)" % L,
 C="n.a.|reasoned|n-4f5997e988|a planted divergent class is not a parity word; the north test is about cycles",
 H="sees|run|%sH_u1_literal.txt, %semp_depth.txt|planted3: 1,333 of 2,000 pairs disagree, sampled share 0.13 (k=16) vs 0.385; planted3pow blind" % (L, EV),
 I="sees|reasoned|n-a3364890cb, n-864fbe9298|first failing step: 'least failed m coprime to six' (multiples of 3 never take an odd step); counts U, V unchanged",
 J="blind|run|%sJ_a6_literal.txt, %sJ_a0_literal.txt|a >= 1: both arms prime to 3, holds (disjoint); a = 0 would see (1,334 of 2,000 disagree)" % (L, L),
 K="blind|run|%sK_s1.txt|holds, 0 failed buyers: failure set disjoint from buyers 82 mod 576" % L,
 L="n.a.|reasoned|n-20576686e0|words never meet multiples of 3 (F = 0 there by definition)",
 M="blind|run|%sM_shield2of23.txt|PARTIAL (2 of 23): holds, disjoint" % L)
G["r5"] = dict(
 B="not run|none|%sB_g.txt|literal 'breaks' is uninformative (3x+1 identity under 5x+1); g not rebuilt" % L,
 C="not run|none|n-8a2d5641da|north word list not rebuilt for multiplier 5 (Paper there: the lattice does not know the multiplier)",
 E="sees|run|%sE_lau.txt, %slau_slopes.txt|reach >= 0.01x violated from x = 8192; slope 0.58 (last half 0.62), toward 0.65" % (L, EV),
 G="blind|run|%sG_ang_5x1.txt|reach-1 set 1,173 of 131,072, far below the floor x^0.867; Collatz baseline trips only because the proxy is one-sided" % L,
 H="sees|run|%sH_u1_literal.txt, %semp_depth.txt|merge share 0.0025 (k=16) vs 0.385; saturates at 0.008 by k=256" % (L, EV),
 I="sees|reasoned|n-a3364890cb, %sI_5x+1_m13.txt|Lau, Inselmann and descent inputs fail; the target itself is TRUE there (entrance counts grow like N^0.65)" % L,
 J="sees|run|%sJ_a6_literal.txt, %semp_merge.txt|merged share 0.0025 vs 0.385 (drop > 1/3): leaves stop merging" % (L, EV),
 K="not run|none|%sK_s1.txt|literal 'breaks' uninformative; tower not rebuilt under 5x+1" % L,
 L="sees|reasoned|%swdens_cyc.txt|5-adic analogue: floor 5^D/C(s-1,D-1) at cycle 13 (q/l = 3/7) grows 8.3 -> 4.0e4 (D = 3..384); weak (rate 1.017^D)" % EV)
G["r6"] = dict(
 B="n.a.|reasoned|n-4f5997e988|a mod-3 map has no 2-adic thread", C="n.a.|reasoned|n-8a2d5641da|E8 set-up needs multipliers prime to the base",
 D="n.a.|reasoned|n-8a2d5641da|same", G="n.a.|reasoned|n-8a2d5641da|same",
 H="sees|run|%sH_u1_literal.txt, %semp_depth.txt|no synchronous merge at any depth to 256 (sampled share 0.000)" % (L, EV),
 J="sees|run|%sJ_a6_literal.txt, %semp_merge.txt|merged share 0.000; low weight: J's pair relation is built for base 2, multiplier 3" % (L, EV))
G["r7"] = dict(
 B="not run|none|%sB_g.txt|literal 'breaks' uninformative; g not rebuilt" % L,
 C="not run|none|backlog #146|north test not rebuilt for the Ouroboros multipliers",
 D="n.a.|reasoned|n-8a2d5641da|band weights are defined for one multiplier",
 E="blind|page|%sE_lau.txt, %slau_slopes.txt|SPLIT: Tao/GGM half blind (page); Lau-shaped proxy at target 1 breaks, reach(1) ~ x^0.50 on 2^10..2^17" % (L, EV),
 G="blind|derived|%slau_slopes.txt|reach-1 set ~ x^0.50, below the floor x^0.867 (same proxy as r5); E8 object not rebuilt" % EV,
 H="sees|run|%semp_depth.txt, %sH_u1_literal.txt|harness share 0 is an artefact (modulus 10); sampled share 0.170 (k=16) saturating at 0.178 (k=256); Collatz 0.381 -> 0.607" % (EV, L),
 J="sees|run|%semp_merge.txt, %sJ_a6_literal.txt|sampled merged share 0.164 vs 0.384 (drop 57%%)" % (EV, L))
G["r9"] = dict(
 G="n.a.|reasoned|n-b85df88e51|a single 2-adic point carries no energy", H="blind|reasoned|n-4a703cfe73|an O(1/sqrt t) exceptional set can hold any single thread point",
 I="n.a.|reasoned|n-a3364890cb|the cap m^512 <= N excludes m near -1 mod 2^(5j)", M="n.a.|reasoned|n-cba029a4ff|chart limit points are natural numbers")
G["r10"] = dict(D="n.a.|reasoned|n-8a2d5641da|definiteness is a cycle-side statement",
 G="blind|reasoned|n-9d640674a1 (via CONTROLS row 10)|3x+5 has the same positive E8 geometry")
G["r12"] = dict(
 I="sees|reasoned|n-016d6fa415 sec. 6|Proposition U fails exactly on offsets not divisible by d, and the note states this scope ('row 12: pass'); so sees, not breaks",
 J="sees|run|%sJ_a6_literal.txt|merge share 0 in all 8 worlds with d != +-1; w-1 blind at 0.385147" % L)
G["r13"] = dict(
 A="blind|run|%sA_forest_k18.txt|identities replay; 304,395 of 326,800 instances visit 5" % L, B="blind|run|%sB_g.txt|2,227 of 2,400 off target" % L,
 E="blind|run|%sE_lau.txt|bound holds, 61,363 failures" % L,
 F="sees|reasoned|n-165bb9f4c9 sec. 3b|P5(n) <-> P5(Tn) fails only at n = 5: the odd law at 5 (or the verified range) is where the chain stops; lemma name not pinned",
 H="blind|run|%sH_u1_literal.txt|share 0.385147 = baseline, 169 of 2,000 pairs disagree" % L,
 J="blind|run|%sJ_a6_literal.txt|share 0.385147, 111 of 2,000 disagree" % L,
 M="blind|run|%sM_shield2of23.txt|PARTIAL: 369 of 400 off target" % L)
G["r14"] = dict(
 A="n.a.|run|%sA_forest_k18.txt|scaled: holds, 0 off target (5 | n is constant on the scaled lattice): no teeth; predicted blind" % L,
 B="n.a.|run|%sB_g.txt|same: holds, no teeth" % L,
 E="blind|run|%sE_lau.txt|bound holds, 13,107 failures" % L,
 H="breaks|derived|r12 x H; %sH_u1_literal.txt|literal offsets 1, 2, 3: share 0, 800 of 2,000 disagree; offset 5: share 0.385147" % L,
 I="sees|run|%sI_w5_m5.txt|failed class 5Z has minimum 5 with entrances 25, 425, 1705 populated (Collatz's own census times 1/5)" % L,
 K="n.a.|run|%sK_s1.txt|scaled: holds, 0 failed buyers (as predicted)" % L,
 L="blind|derived|%swdens_cyc.txt|the failed class is the scaled trivial cycle (mean gap 2): floor decays" % EV,
 M="n.a.|run|%sM_shield2of23.txt|same as A; PARTIAL" % L)
G["r16"] = dict(
 J="blind|run|%sJ_a6_literal.txt, %semp_depth.txt|share 0.385147 literal and scaled; depth profile equals Collatz's to k = 256 within noise" % (L, EV),
 K="blind|run|%sK_s1.txt|1,184 of 2,000 buyers failed, mechanics fine" % L,
 L="sees|reasoned|%swdens_cyc.txt|the restriction z >= 1 is sign-sensitive: floor at z = 5 is 1.7e5 (D=64), at 17 is 1.7e8 (D=224)" % EV,
 M="blind|run|%sM_shield2of23.txt|PARTIAL: 129 of 402 off target" % L)
G["r17"] = dict(
 A="blind|run|%sA_forest_k18.txt|w37: 100,589 off target; w7, w31: holds (every sampled unit shares the fate of 1: no teeth)" % L,
 B="blind|run|%sB_g.txt|w37 blind; w7, w31 no teeth" % L,
 C="sees|page|n-eb51b2fb80|page state kept; reruns on w37, w31 not run",
 I="sees|run|%sI_w7_m7.txt, %sI_w37_m37.txt, %sI_w31_m31.txt|at m = d the entrances e = 8, 10 are populated (ratio 24.7-24.8 = Collatz's 24.83); unit cycles 19, 23, 29 of w37 not run" % (L, L, L),
 J="blind|run|%sJ_a6_scaled.txt|w37: 729 of 2,000 disagree; w7, w31 no teeth" % L,
 K="blind|run|%sK_s1.txt|w37: 1,173 failed buyers; w7, w31 no teeth" % L,
 L="blind|derived|%swdens_cyc.txt|all cycles have mean gap >= 1.917 > 1.6418: the floor decays" % EV,
 M="blind|run|%sM_shield2of23.txt|PARTIAL: w37 161 of 400 off target" % L)
G["r18"] = dict(
 A="blind|derived|r1 x A (w5)|instances with fates 19, 187, 347 present", B="blind|derived|r1 x B (w5)|same run",
 C="not run|none|n-8a2d5641da|E8 north rerun on the 347 cycle not run (expected sees, as r2)",
 E="blind|derived|r1 x E (w5)|reach density linear in w5; label entrance:347 not run",
 G="blind|derived|r1 x G (page)|same world as r1",
 H="breaks|derived|r12 x H|literal offsets in 3x+5",
 K="blind|derived|%sK_s1.txt|w5: least failed buyer 1562 has fates 187 / 347" % L,
 L="sees|reasoned|%swdens_cyc.txt|347 is an unbalanced cycle point (q/l = 17/27 > 0.6091)" % EV,
 M="blind|derived|r1 x M (w5)|partial input")
G["r19"] = dict(
 A="blind|run|%sA_forest_k18.txt|plant5: 304,395 of 326,800 off target, no arm through 5 before its clock" % L,
 B="blind|run|%sB_g.txt|all four plants blind" % L,
 C="blind|reasoned|n-016d6fa415 (a)|the planted cycle {5, 10} is not a parity word",
 E="blind|run|%sE_lau.txt|bound holds in all four" % L,
 F="sees|reasoned|n-165bb9f4c9 sec. 3b|T'(5) = 10 contradicts the odd law at n = 5; lemma name not pinned",
 G="blind|derived|r13 x G (page)|plant5 is the label visits 5",
 H="blind|run|%sH_u1_scaled.txt, %sH_u1_literal.txt|scaled plants blind at 0.385147; plant5 literal blind" % (L, L),
 J="blind|run|%sJ_a6_scaled.txt|blind at 0.385147; plant5 literal blind" % L,
 L="blind|derived|%swdens_cyc.txt|plant5 changes no word; pm23-w5 has q/l = 3/5 (floor flat); the 3x-1 members are r16" % EV,
 M="blind|run|%sM_shield2of23.txt|PARTIAL" % L)
G["r20"] = dict(I="n.a.|reasoned|n-a3364890cb|the target claims no all-residue bound")
PAGE_NOTE = {("r4", "A"): "run-consistent: holds, callers prime to 3", ("r4", "E"): "run-consistent: planted3 reach 2/3, planted3pow 9 failures",
 ("r5", "A"): "literal breaks is uninformative", ("r12", "H"): "run-consistent: share 0 for u = 1, 2, 3 in all 8 worlds d != +-1; u = 5 in w5 gives 0.385147",
 ("r13", "K"): "run-consistent: least failed buyer 2386", ("r14", "J"): "run-consistent in literal mode (share 0); scaled 'holds' is the wrong mode for this row",
 ("r16", "H"): "run-consistent", ("r16", "A"): "run-consistent", ("r16", "B"): "run-consistent", ("r16", "E"): "run-consistent",
 ("r17", "E"): "run-consistent: w7 6/7, w31 30/31", ("r17", "H"): "run-consistent via w37", ("r16", "I"): "census: m = 5 and 17 populated",
 ("r18", "I"): "census reproduces 283,426 / 12,095 / 30,717", ("r19", "I"): "census: m = 23 via 29, 121", ("r19", "K"): "run-consistent"}
NAME = {"S": "sees", "B": "blind", "X": "breaks", "N": "n.a.", "s": "sees", "b": "blind", "x": "breaks", "n": "n.a."}
TEETH = {"sees": "teeth", "breaks": "teeth", "blind": "blind", "n.a.": "n.a."}
cells, score = [], []
for line in PRED.splitlines():
    f = line.split("|"); rid = f[0]
    for (cid, _, ctype), code in zip(COLS, f[1:]):
        known = code[0].isupper() and len(code) == 1
        pred = None if known else NAME[code[-1]]
        spec = G[rid].get(cid)
        if spec:
            st, basis, ev, cm = spec.split("|", 3)
        else:
            assert known, (rid, cid, code)
            st, basis, ev, cm = NAME[code], "page", "docs/CONTROLS.md, BRIEF.md", PAGE_NOTE.get((rid, cid), "")
        hit = None
        if pred and st in TEETH:
            if basis == "page":            # extension of a known cell that was not run
                hit = None
            else:
                hit = "hit" if st == pred else ("coarse" if TEETH[st] == TEETH[pred] else "miss")
        c = dict(row=rid, col=cid, state=st, basis=basis, prediction=pred, prediction_code=code, hit=hit, evidence=ev, comment=cm)
        cells.append(c)
        if hit: score.append(c)
rtype = {r[0]: r[2] for r in ROWS}; ctype = {c[0]: c[2] for c in COLS}
def tally(key):
    t = collections.defaultdict(lambda: [0, 0, 0])
    for c in score:
        k = key(c); t[k][0] += 1; t[k][1] += c["hit"] == "hit"; t[k][2] += c["hit"] in ("hit", "coarse")
    return {k: dict(scored=v[0], strict=v[1], coarse=v[2]) for k, v in sorted(t.items())}
summary = dict(
 cells=len(cells), states=dict(collections.Counter(c["state"] for c in cells)), bases=dict(collections.Counter(c["basis"] for c in cells)),
 predicted=sum(1 for c in cells if c["prediction"]), scored=len(score),
 strict_hits=sum(c["hit"] == "hit" for c in score), coarse_hits=sum(c["hit"] in ("hit", "coarse") for c in score),
 by_row_type=tally(lambda c: rtype[c["row"]]), by_col_type=tally(lambda c: ctype[c["col"]]), by_col=tally(lambda c: c["col"]),
 by_basis=tally(lambda c: c["basis"]), misses=[dict(row=c["row"], col=c["col"], predicted=c["prediction"], state=c["state"], kind=c["hit"]) for c in score if c["hit"] != "hit"])
out = dict(title="Cheap-tests matrix: 17 controls x 13 approaches", evaluator="Dingus68 (Fable 5.2), 14 Dec 2026",
 legend=dict(sees="the control trips a step the approach uses (the control has teeth, the approach is not refuted)", blind="the approach's objects go through although the conclusion is false in the control",
  breaks="the approach's own stated claim covered the setting and fails there", **{"n.a.": "the control cannot be posed for the approach, or has no failing instance in its domain", "not run": "needs an object rebuilt under the control's map; prediction kept"}),
 bases=dict(page="already on the controls page or in a cited note", run="harness or evaluator script on exact integers", derived="follows from another cell", reasoned="paper reading by the evaluator, not Lean-checked", none="no evidence yet"),
 scope="A control result about an approach is not a theorem about Collatz. Nothing here is Lean-checked except the Shield chart and the landed chain themselves.",
 rows=[dict(key=k, name=n, type=t) for k, n, t in ROWS], columns=[dict(key=k, name=n, type=t) for k, n, t in COLS], cells=cells, summary=summary)
json.dump(out, open("work/matrix/matrix.json", "w"), indent=1)
s = summary
print({k: s[k] for k in ("cells", "states", "bases", "predicted", "scored", "strict_hits", "coarse_hits")})
for k in ("by_row_type", "by_col_type", "by_col", "by_basis"): print(k, s[k])
print("misses", [(m["row"], m["col"], m["predicted"], m["state"], m["kind"]) for m in s["misses"]])
# per-column / per-row state profile
for cid, _, _ in COLS:
    print(cid, dict(collections.Counter(c["state"] for c in cells if c["col"] == cid and c["state"] != "n.a.")))
for rid, _, _ in ROWS:
    print(rid, dict(collections.Counter(c["state"] for c in cells if c["row"] == rid and c["state"] != "n.a.")))
