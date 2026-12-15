#!/usr/bin/env python3
"""Cards added by Sorbet89 (15 Dec 2026): Crandall 1978, Applegate-Lagarias I/II (author preprints), Lagarias 1985 (SFU HTML), two Mazur manuscripts.
Paraphrased only. Usage: build_cards_v3.py >> cards.jsonl"""
import json
def K(n, v, role, m, expr=None):
    d = {"name": n, "value": v, "meaning": m, "role": role}
    if expr: d["expr"] = expr
    return d
def L(t, r, b="note_cites"): return {"target": t, "relation": r, "basis": b}
def C(pk, rid, kind, mp, mapnote, objs, q, claim, consts, cond, ref, wb, wbr, ros, links, conf, src="statements", ocr="good"):
    print(json.dumps(dict(paper_key=pk, result_id=rid, kind=kind, map=mp, map_note=mapnote, objects=objs, quantifier=q, claim=claim,
        constants=consts, conditional_on=cond, refereed=ref, world_blind=wb, world_blind_reason=wbr, rosetta_terms=ros,
        project_links=links, confidence=conf, statement_source=src, ocr_quality=ocr), ensure_ascii=False))
CR="W2908191471"; CN="C: odd-to-odd map C(x)=(3x+1)/2^e (paper's own)"
C(CR,"Thm 4.1","theorem","syracuse",CN,["integers with finite height","sequences of exponents a_i"],"structural",
 "Every odd integer above 1 with a finite trajectory to 1 corresponds to exactly one admissible exponent sequence, and every admissible sequence evaluates to such an integer: an explicit bijection between the convergent set and a set of exponent words.",[],None,True,"unknown","Inverse-branch encoding specific to 3x+1; the counting proof then needs the 3^k/2^sum drift.",["inverse tree / predecessor encoding"],[],0.8,"fulltext","fair")
C(CR,"Thm 6.1","theorem","syracuse",CN,["odd m <= x with finite height","counting function pi(x)"],"lower_bound_count",
 "There is a positive constant c such that, for large x, at least x^c odd integers up to x reach 1; the constant is not made explicit in the text (later authors compute it as about 0.057).",[K("exponent","unspecified","exponent","count exponent, positive but not stated numerically")],None,True,"unknown","Counting of admissible exponent words via Thm 5.1; computer-free, first power-law lower bound.",["predecessor count exponent ladder"],[],0.85,"fulltext","fair")
C(CR,"Thm 7.3","theorem","syracuse",CN,["nontrivial cycles of C","period k"],"finite_check",
 "Any nontrivial cycle of the odd-to-odd map would have period larger than 17985, using that no cycle element below 10^9 exists and a continued-fraction (convergents of log2 3) argument.",[K("period_min",17985,"bound","least possible period of a nontrivial cycle"),K("floor",1e9,"threshold","computational verification floor for cycle minima","10^9")],None,True,"unknown","Needs a verification floor; the continued-fraction part is arithmetic about log2 3.",["cycle length lower bound","verification floor"],[],0.85,"fulltext","fair")
C(CR,"Cor 7.1","corollary","syracuse",CN,["cycle equation","exponent sequence 0=A_0<...<A_k"],"structural",
 "An odd m>1 lies in its own trajectory with period k exactly when m(2^{A_k}-3^k) equals an explicit sum of terms 2^{A_i}3^{k-1-i} for some increasing sequence A.",[],None,True,"unknown","Standard cycle equation; world-explicit in its constants 2 and 3.",["cycle equation"],[],0.8,"fulltext","fair")
AL1="W2028956244"; AM="T: (3x+1)/2 odd, x/2 even (paper's own)"
C(AL1,"Thm 1.1","theorem","T",AM,["k-step predecessors of a target a, 3 not dividing a","leaf count n_k(a)"],"rate",
 "For a target not divisible by 3, the number of depth-k leaves in its predecessor tree is squeezed between two exponential rates of about 1.302 and 1.358 to the k for all large k, proved by exhaustive computer search of depth-30 trees.",[K("lower_rate",1.302053,"rate","growth base lower bound","1.302053"),K("upper_rate",1.358386,"rate","growth base upper bound","1.358386"),K("depth",30,"count","tree depth searched")],None,True,"unknown","Computer-assisted bound on a tree of the 3x+1 inverse branches; other worlds not measured.",["predecessor tree growth"],[],0.9,"fulltext","good")
C(AL1,"Thm 1.2","theorem","T",AM,["pi_a(x) = #{n<=x : orbit reaches a}"],"lower_bound_count",
 "For each target a not divisible by 3 there is a constant c_a>0 with at least c_a x^0.65 integers up to x reaching a, obtained from large-deviation (Chernoff) bounds on weighted leaves of depth-30 trees.",[K("exponent",0.65,"exponent","count exponent (text value .65; summary elsewhere cites .643)")],None,True,"unknown","Computer-assisted tree search plus Chernoff estimate.",["predecessor count exponent ladder"],[],0.9,"fulltext","good")
AL2="W2087209603"
C(AL2,"Thm 1.1","theorem","T",AM,["pi_a(x)","Krasikov difference inequalities","linear programs"],"lower_bound_count",
 "For each target not divisible by 3 the count of integers up to x reaching it is at least c_a x^0.81 for x at least a, derived by a computer-found feasible linear program built from Krasikov's system of difference inequalities (level 9).",[K("exponent",0.81,"exponent","count exponent")],None,True,"unknown","Linear-program certificate; needs 3x+1 residue structure.",["predecessor count exponent ladder"],[],0.9,"fulltext","good")
L85="W2076882011"; LN="T: (3x+1)/2 odd, x/2 even (paper's own)"
C(L85,"Thm A (Terras)","theorem","T",LN,["stopping time","set of n with stopping time >= k"],"natural_density",
 "The set of integers with a given stopping time length has a limiting asymptotic density, and these densities sum to one, so almost every integer has a finite stopping time.",[],None,True,"unknown","Restated from Terras 1976; parity-cylinder argument.",["Terras stopping time","almost all"],[],0.75,"fulltext","poor")
C(L85,"Thm B","theorem","T",LN,["parity vector of length k","residues mod 2^k"],"structural",
 "The length-k parity vector map is periodic modulo 2^k and the induced map on residue classes is a permutation whose order is a power of 2.",[],None,True,"unknown","Exact combinatorics; formulas are lost in the HTML text so the statement is read from prose.",["parity vectors <-> residues mod 2^k"],[],0.7,"fulltext","poor")
MZ1="pa:mazur-positive-density-log-time"; MN="C: n/2 even, 3n+1 odd, every application counted (paper's own)"
C(MZ1,"Thm 1.1","theorem","C",MN,["tau(n) time to reach 1","n < X"],"natural_density",
 "There are an explicit positive rational c and explicit integer X0 such that for every X at least X0 at least cX integers below X reach 1 within about 10.46 log n steps; so convergence in logarithmic time holds on a set of positive lower density. Density one is not claimed, c is astronomically small and X0 astronomically large.",[K("time_constant",10.46,"rate","steps per log n","523/50"),K("density","explicit rational c (tiny)","density","positive lower density constant")],None,False,"unknown","Finite ternary mixing plus weighted inverse orbits and one seed; mixing is specific to the 3n+1 map. AI-assisted, unrefereed, Lean-formalised by the author's own account (statement not reviewed by us).",["positive lower density of convergent set","time-controlled descent"],[L("n-838df1e130","cousin")],0.7,"fulltext","good")
MZ2="pa:mazur-positive-lower-density-predecessors"
C(MZ2,"Thm 1.1","theorem","C",MN,["P(a) = integers whose orbit hits a","fixed target a, 3 not dividing a"],"natural_density",
 "For every positive target a not divisible by 3 the set of starting integers whose orbit reaches a has positive lower natural density, with no assumption that a reaches 1 or avoids cycles; constants depend on a.",[K("density","c_a > 0, depends on a","density","positive lower density constant")],None,False,"unknown","Weighted inverse-orbit estimate plus a nonperiodic predecessor of every eligible target; unrefereed, Lean-formalised by author's account.",["positive predecessor density","predecessor density of a target"],[L("n-838df1e130","cousin")],0.7,"fulltext","good")
C(MZ2,"Cor 1.2","corollary","C",MN,["set G of integers reaching 1","complement E"],"structural",
 "Either every positive integer reaches 1, or the set of integers failing to reach 1 has positive density; hence density-one convergence would imply the conjecture. This is a conditional criterion; it does not prove the density hypothesis.",[],None,False,"unknown","Follows from Thm 1.1 applied to a nonconvergent orbit's target; the statement is about the density criterion, not progress toward it.",["density-one convergence criterion"],[],0.7,"fulltext","good")
