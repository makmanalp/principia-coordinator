#!/usr/bin/env python3
"""Cards added in the v2 pass (Sorbet86). Paraphrased only. Usage: build_cards_v2.py >> cards.jsonl (after migrate_v2)."""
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
TN = "T: (3n+1)/2 on odd, n/2 on even (paper's own)"
# --- Terras 1976 (OCR of open IMPAN scan)
TER = "W2151214850"
C(TER,"Thm 1.2 (periodicity)","theorem","T",TN,["parity/encoding vector of length k","residues mod 2^k"],"structural",
 "Two positive integers have the same length-k parity vector exactly when they are congruent mod 2^k.",[],None,True,"unknown","Exact combinatorics of x/2 versus (3x+1)/2; every parity word occurs once per period.",["parity vectors <-> residues mod 2^k","Terras/Everett cylinders"],[],0.85,"fulltext","fair")
C(TER,"Thm 1.11","theorem","T",TN,["stopping time chi(n)","density of {n: chi(n) >= l}"],"natural_density",
 "For each l the set of n whose stopping time is at least l has a natural density, equal to the probability of the corresponding parity events.",[],None,True,"unknown","Parity-cylinder density; analogous statements exist for other maps with the same mixing structure but not checked here.",["Terras stopping time","coefficient stopping time"],[],0.75,"fulltext","fair")
C(TER,"Thm 1.17","theorem","T",TN,["distribution function F(k) of stopping time"],"natural_density",
 "The density of integers with stopping time above k decreases to zero, so almost every integer has a finite stopping time.",[],None,True,"unknown","Uses 3^a/2^k drift; Terras's argument is a large-deviation estimate on parity words, world-agnostic in shape.",["Terras stopping time","almost all"],[L("n-ef9e64f9df","cousin")],0.8,"fulltext","fair")
C(TER,"Conj 2.9","conjecture","T",TN,["stopping time tau","coefficient stopping time chi"],"all_n",
 "The ordinary stopping time equals the coefficient stopping time for every n at least 2.",[],None,True,"unknown","Conjecture; the coefficient stopping time is purely 3^q<2^k, so it is world-sensitive through the constants.",["coefficient stopping time"],[],0.75,"fulltext","fair")
# --- Lagarias 1990 (OCR of open IMPAN scan)
LG = "W328102545"
GM = "T: (3x+1)/2 on odd, x/2 on even; T_k is the 3x+k variant (paper's own)"
C(LG,"Thm 2.1","theorem","3x+d",GM,["periodic points of 3x+1 map","0-1 vectors of length n"],"exists",
 "Every 0-1 vector determines a unique rational (2-adic) point that is periodic with that parity sequence, given by an explicit closed formula.",[],None,True,"unknown","Closed formula x(v)=N(v)/D(v); same shape works for T_k with the denominator 2^n-3^l.",["parity vectors <-> residues mod 2^k","cycle denominator 2^n - 3^l"],[],0.85,"fulltext","fair")
C(LG,"Cor 2.1b","corollary","3x+d",GM,["divergent trajectory","parity sequence"],"structural",
 "A divergent trajectory must have an aperiodic parity sequence.",[],None,True,"unknown","Follows from injectivity of parity sequence on the rationals in Z_(2); generic for 3x+d.",[],[],0.8,"fulltext","fair")
C(LG,"Thm 3.1","theorem","3x+d",GM,["primitive cycles of T_k","denominator k"],"exists",
 "There are infinitely many k congruent to 1 mod 6 for which T_k has no primitive cycle of period below a power k^(1/3) scale.",[K("exponent",0.333,"exponent","period threshold power of k (one third)","1/3")],None,True,"unknown","This is a statement about families T_k, world-explicit.",["3x+d world","primitive cycle"],[],0.7,"fulltext","fair")
C(LG,"Thm 3.5","theorem","3x+d",GM,["negative cycle element","primitive cycles of T_k"],"all_n",
 "A negative number cannot lie in a primitive cycle of T_k once k exceeds its absolute value.",[],None,True,"yes","Explicit about the world: -1 is in a primitive cycle for T_1 and for no other T_k; this is a multi-world statement.",["3x+d world","negative cycle"],[],0.75,"fulltext","fair")
# --- Moller 1978 (German, OCR)
MO = "W996094551"
C(MO,"Satz 1","theorem","generalized","Hasse-Syracuse (m,d,R_d) algorithm: n -> (m n - r)/d^a with residue system R_d; paper's own",["Hasse algorithm H(m,d,R)","set L of n with an iterate below n"],"natural_density",
 "When the multiplier m is below d to the power d/(d-1), the set of integers having an iterate below the starting value (plus multiples of d) has natural density one.",[K("threshold","d^(d/(d-1))","threshold","largest multiplier for the density result","d^(d/(d-1))")],None,True,"yes","The statement is parametrised by (m,d); it is a Terras/Tao-type density statement for a whole family of worlds.",["generalized Syracuse","Terras-type density"],[],0.8,"fulltext","fair")
C(MO,"Conj (i)-(ii)","conjecture","generalized","Hasse-Syracuse (m,d,R_d)",["finiteness of exceptional set","pure periods"],"all_n",
 "The exceptional set is finite exactly when m is below d^(d/(d-1)), and the set of pure periods is always finite.",[],None,True,"yes","Parametrised family; Moller states it as a conjecture beyond the density theorem.",["generalized Syracuse"],[],0.7,"fulltext","fair")
# --- Sander 1990
SA = "W949302095"
C(SA,"Thm 1","theorem","syracuse","odd-to-odd C(b) = (3b+1)/2^e(b) (paper's own)",["descending odd integers","congruence class (2^(2m)-1)/3 mod 2^(2m-1)"],"structural",
 "If all odd numbers in one arbitrarily thin congruence class of the form (2^(2m)-1)/3 mod 2^(2m-1) reach 1, then every odd positive integer reaches 1.",[],None,True,"no","Reaching 1 is the conjectured sink; the reduction uses 4b+1 -> b equivalence specific to 3x+1.",["tree 4b+1 branching","sufficient thin class"],[],0.85,"fulltext","fair")
C(SA,"Thm 2","theorem","syracuse","odd-to-odd C(b) (paper's own)",["count of descending integers up to x"],"lower_bound_count",
 "The number of odd integers up to x that reach 1 is at least a power of x with exponent three tenths.",[K("exponent",0.3,"exponent","count exponent (OCR of exponent 3/10, check)","3/10")],None,True,"unknown","Counting argument over the inverse tree; world-transfer not studied.",["Crandall exponent","predecessor tree growth"],[],0.7,"fulltext","fair")
# --- Buttsworth-Matthews 1990
BM = "W790580293"
C(BM,"Thm","theorem","generalized","d-residue-class maps x -> (m_i x - r_i)/d (paper's own); Collatz is d=2",["ergodic sets mod m","Markov matrix of residue classes"],"structural",
 "For generalized Collatz maps with coprime multipliers, ergodic sets mod m are classified: with m built from primes dividing the multiplier products there is exactly one; otherwise the only ergodic set is Z or is determined by a gcd condition.",[],None,True,"yes","Family result in (m_i,d,r_i); explicitly separates worlds (e.g. 3|m versus not).",["ergodic set mod m","residue-class Markov chain"],[],0.7,"fulltext","fair")
# --- abstract-only, legal abstract level
C("W2908191471","Main result","theorem","syracuse","C(m) = (3m+1)/2^e(m), odd-to-odd (abstract)",["numbers up to x that reach 1"],"lower_bound_count",
 "The number of odd m up to x satisfying the conjecture is at least a positive power of x.",[K("exponent",0.057,"exponent","exponent as computed by Sander from Crandall's proof","approx")],None,True,"unknown","Counting via inverse tree; abstract-level reading.",["Crandall exponent"],[],0.7,"abstract","good")
C("W2908191471","Cycle bound","theorem","syracuse","odd-to-odd (abstract)",["nontrivial cycle length k"],"for_x_large",
 "Any nontrivial cycle would need more than 17985 steps.",[K("k_min",17985,"bound","minimum cycle length")],None,True,"unknown","Computational bound; changes with floor, abstract-level.",["cycle length lower bound"],[],0.7,"abstract","good")
C("W2075113705","Main result","theorem","C","s(n)=n/2 or 3n+1 (abstract)",["nontrivial cycles"],"for_x_large",
 "A Collatz cycle other than 4,2,1 would have many thousands of terms.",[],None,True,"unknown","Computation-driven bound; abstract-level.",["cycle length lower bound"],[],0.6,"abstract","good")
C("W1572082656","Main result","theorem","syracuse","3x+1 conjecture numbers theta(x) (abstract; fraction garbled in text)",["numbers up to x that reach 1","difference inequalities"],"lower_bound_count",
 "A system of difference inequalities yields a power lower bound for the count of integers satisfying the conjecture, improving Crandall's.",[K("exponent",0.4286,"exponent","exponent apparently 3/7 (abstract text garbled)","3/7 (unverified)")],None,True,"unknown","Counting via inverse trees; exponent read from a garbled abstract, confidence reduced.",["Krasikov inequalities"],[],0.5,"abstract","poor")
C("W2013372732","Main result","theorem","T","T(n) = (3n+1)/2 or n/2 (abstract)",["total stopping time sigma_infinity"],"exists",
 "Infinitely many integers have finite total stopping time above 6.14316 times log n.",[K("c",6.14316,"bound","coefficient of log n")],None,True,"unknown","Large tree search; also reproduced as Thm 2.3 of Kontorovich-Lagarias 2009.",["total stopping time"],[],0.9,"abstract","good")
C("W2028956244","Main result","theorem","T","T(x) = (3x+1)/2 or x/2 (abstract)",["predecessor counts n_k(a)","pi_a(x)"],"lower_bound_count",
 "For targets not divisible by 3, the number of k-step predecessors grows between 1.302^k and 1.359^k and pi_a(x) is at least a power of x with exponent 0.65.",[K("exponent",0.65,"exponent","count exponent for pi_a(x)"),K("lower_base",1.302,"rate","lower growth base of predecessor count"),K("upper_base",1.359,"rate","upper growth base")],None,True,"unknown","Tree-search computation; abstract-level.",["inverse iterate lower bound"],[L("n-ef9e64f9df","cousin","search_hit")],0.85,"abstract","good")
C("W2087209603","Main result","theorem","T","T(x) = (3x+1)/2 or x/2 (abstract)",["pi_a(x)","Krasikov difference inequalities"],"lower_bound_count",
 "For targets not divisible by 3, pi_a(x) is at least a power of x with exponent 0.81.",[K("exponent",0.81,"exponent","count exponent")],None,True,"unknown","Nonlinear-programming proof; abstract-level.",["inverse iterate lower bound"],[L("n-ef9e64f9df","cousin","search_hit")],0.9,"abstract","good")
C("W2012709580","Main result","theorem","T","T: (3x+1)/2 / x/2 (abstract on publisher page)",["nontrivial cyclic orbit"],"for_x_large",
 "A nontrivial cycle would contain at least about 17 million elements.",[K("length",17087915,"bound","minimum number of elements in a nontrivial cycle")],None,True,"unknown","Continued-fraction computation; abstract-level only (full text not retrieved).",["cycle length lower bound"],[L("n-7abdb27147","cousin","search_hit")],0.7,"abstract","good")
# --- next by PageRank with local text
KL9 = "W1489589471"
C(KL9,"Thm 2.2","theorem","T","T: (3x+1)/2 / x/2 (paper's own)",["lambda-stopping time","set S_lambda(k)"],"natural_density",
 "For each fixed lambda the set of integers whose lambda-stopping time is at most k has a natural density, which rises to one as k grows.",[],None,True,"unknown","Parity-cylinder density as in Terras; generic.",["Terras stopping time"],[],0.75)
C(KL9,"Thm 2.4","theorem","T","T(x)",["3x+1 tree sizes N_k(a)"],"rate",
 "For each target not divisible by 3 the number of k-step predecessors lies between two exponential rates, 1.302 and 1.358 per step.",[K("lower_base",1.302053,"rate","lower growth base"),K("upper_base",1.358386,"rate","upper growth base")],None,True,"unknown","Computed bounds from Applegate-Lagarias; survey statement.",["predecessor tree growth"],[],0.8)
MAT = "W1044799907"
C(MAT,"Thm 3.1","theorem","generalized","residue-class maps mod d (paper's own)",["ergodic sets mod m","Borel measures"],"structural",
 "The ergodic sets of the generalized Collatz map are classified (the whole of Z, sets depending on divisors of a discriminant, and intersections) and each supports a determined invariant measure.",[],None,True,"yes","Family statement in the multiplier data; explicitly world-parametrised.",["ergodic set mod m","Markov measure"],[],0.7)
KO = "W2095491956"
C(KO,"Thm 2.4","theorem","other","real-line extension U of the 3x+1 map (paper's own)",["cycles of a real-variable map U"],"all_n",
 "The real-variable extension U has no cycles at all.",[],None,True,"unknown","Statement concerns a real-extension; its relation to the integer world is only through restriction.",["real 3x+1 problem"],[],0.6)
SI = "W1978149648"
C(SI,"Cor 3","corollary","3x+d","3x+q, q coprime to 6 (paper's own)",["m-cycles","K odd terms"],"for_x_large",
 "For q=5 any m-cycle with large enough entries needs a number K of odd terms of order tens of thousands, depending on m.",[K("K_min",79335,"bound","K bound when m=1, q=5")],None,True,"yes","Parametrised by q; the bound is stated per world.",["m-cycle","Simons-de Weger method"],[L("n-7abdb27147","cousin","search_hit")],0.6)
RT = "W4407126897"
C(RT,"Thm 1.3","theorem","T","T: (3x+1)/2 / x/2 (paper's own)",["paradoxical Collatz sequences"],"finite_check",
 "There are exactly 593 paradoxical sequences starting at or below 4614, and any further one must start above about 2.8e19.",[K("count",593,"count","paradoxical sequences below 4614")],None,False,"unknown","Computation-backed; arXiv 2025/26 preprint.",["paradoxical sequence"],[],0.8)
C(RT,"Thm 3.2","theorem","T","T: (3x+1)/2 / x/2",["paradoxical sequences","infinite stopping time n"],"exists",
 "If some integer has infinite stopping time then infinitely many paradoxical sequences start at integers of the form 2^k n.",[],None,False,"unknown","Conditional in the sense that existence of an infinite-stopping-time integer is open.",["paradoxical sequence"],[],0.8)
# --- Leen 2026 (author-hop items)
LEEN_G = "W7214782512"
C("W7221088804","Prop 1.1","proposition","T","T: (3x+1)/2 / x/2",["predecessor density","stochastic 3x+1 model"],"natural_density",
 "The stochastic 3x+1 model's predecessor counts have positive density, as asserted in the paper's own model theorem.",[],None,False,"unknown","Cited in n-838df1e130 as a cousin; statement only seen at abstract level in this pass.",["Wirsching random variable"],[L("n-838df1e130","cousin","note_cites")],0.5,"abstract","good")
# --- Said Duran 2026
SD="W7249728146"
C(SD,"Main theorem","theorem","T","T: (3n+1)/2 / n/2 (paper's own)",["Terras coefficient stopping time tau","orbits with few local maxima"],"all_n",
 "Terras's coefficient stopping-time conjecture is proved for sequences with few local maxima, via an explicit block structure of the 2-adic residue classes.",[],None,False,"unknown","The proof is about the 3^q<2^k comparison; behaviour under other (a,b) not examined here.",["coefficient stopping time"],[],0.6,"abstract")
C("W7250271986","Lemma 5.1","lemma","T","T(n)",["injective orbit","infinite stopping time"],"structural",
 "An orbit with no finite coefficient stopping time never repeats a value, equivalently it is unbounded.",[],None,False,"unknown","Elementary; companion to the paper's collision count (Lean-verified per abstract).",["injective orbit"],[],0.7)
C("W7250261202","Prop 4.1","proposition","3x+d","T_{q,r}(x) = (qx+r)/2 odd, x/2 even (paper's own)",["balanced merging","a_{q,r}(n)"],"structural",
 "The count of balanced-merging residue pairs is unchanged when the offset r is replaced by -r.",[],None,False,"yes","Stated across (q,r); explicitly a family result.",["pair coalescence","balanced coalescence"],[L("n-838df1e130","cousin","note_cites")],0.7)
C("W7250271420","Thm 4.1","theorem","C","Collatz heights, Gao's question (paper's own)",["consecutive integers with equal height","total stopping time"],"natural_density",
 "The set of n whose consecutive partner has equal finite height but a different total stopping time has natural density zero.",[],None,False,"no","Height is time to reach 1; the criterion uses that target, so it is world-specific.",["pair coalescence","height"],[L("n-838df1e130","cousin","note_cites")],0.7)
C("W7251910999","Prop 3.1","proposition","T","T: shortcut Collatz",["merge relation n ~ m","trajectories meeting"],"structural",
 "Merging (eventually common iterate) is an equivalence relation, and n reaches 1 exactly when n merges with 1.",[],None,False,"no","Defined relative to the sink 1; a Lean-checked certificate on residue classes mod 9*2^a is the paper's tool.",["merge","contact T^i x = T^j y"],[],0.7)
C("W7250403882","Thm 1","theorem","T","shortcut map T",["labelled Collatz image of an interval","pairs (value, odd count)"],"structural",
 "The number of distinct (value, odd-step-count) pairs on a translated dyadic interval of length 2^k splits into a linear part plus a bounded residue term, with an exact maximum formula.",[],None,False,"unknown","Exact combinatorics of 2^k blocks.",["parity vectors <-> residues mod 2^k"],[],0.6,"abstract")
# --- Allikvere 2026
C("W7172098832","Thm 1.1","theorem","T","T: (3x+1)/2 / x/2",["pi_a(x)","Krasikov-Lagarias linear program level 20"],"lower_bound_count",
 "For every target not divisible by 3, the count of integers reaching it is at least a power of x with exponent 0.9145, from a feasibility certificate of the Krasikov-Lagarias linear program at level 20.",[K("exponent",0.9145,"exponent","count exponent"),K("lambda",1.885,"rate","feasible growth base 377/200","377/200")],None,False,"unknown","Computer-assisted certificate (Zenodo package); unrefereed; the exponent is log2(lambda).",["Krasikov-Lagarias exponent","inverse iterate lower bound"],[L("n-57f55b759e","cousin","note_cites")],0.8)
C("W7171055890","Thm 2.3","theorem","other","Bernstein-Lagarias conjugacy Phi: Z_2 -> Z_2 (paper's own)",["conjugacy image of aperiodic parity word","rational 2-adic integers"],"structural",
 "If an aperiodic parity word shares a very long prefix with an eventually periodic word then its image under the conjugacy cannot be rational, with an explicit prefix-length bound.",[],None,False,"unknown","About the 3x+1 conjugacy; analogues for 3x+d not examined.",["Bernstein-Lagarias conjugacy"],[],0.7)
# --- Redero 2026 (unrefereed; reductions)
C("W7164162401","Prop 1.6","proposition","T","odd-to-odd with anti-9 lift (paper's own)",["residual branches of compact L=7 certificate"],"structural",
 "The paper claims every residual branch from its compact L=7 frontier certificate falls in a closed family under six explicit operations.",[],"the finite certificate being valid; a reduction, not a proof of the conjecture",False,"no","Anti-9 lift and L=7 are 3x+1 specific constants; unrefereed.",["anti-9 reduction"],[],0.5,"fulltext")
C("W7160936283","Cor 2.2","corollary","syracuse","odd-to-odd (French text)",["odd multiples of 3","anti-9 lift"],"structural",
 "If every odd multiple of 3 reaches 1 then every positive integer reaches 1.",[],None,False,"no","Reduction to the target 1; the lift uses 2^r y = 1 mod 9.",["anti-9 reduction"],[],0.8)
C("W7125864506","Lemma 4.4","lemma","ax+b","T_{a,b}(n)=n/2 even, an+b odd; a>=3 odd, b>0 odd, gcd(a,b)=1 (paper's own)",["source vertex a*u","reduced odd value"],"structural",
 "A source vertex a*u reaches its reduced odd value after one odd step and then a fixed number of halvings.",[],None,False,"yes","Family (a,b); the same proof pattern in all admissible worlds; unrefereed.",["anti-a^2 lift"],[],0.6)
C("W7125825184","Lemma 3.1","lemma","ax+b","5x+1 map (paper's own)",["anti-25 lift","orders ord_25(2)=20"],"structural",
 "Every odd y prime to 5 has a unique shift r in 1..20 giving an odd preimage source divisible by 5 under the 5x+1 map.",[K("ord",20,"count","order of 2 mod 25")],None,False,"yes","Written for 5x+1; mirrors the 3x+1 anti-9 lift.",["anti-a^2 lift"],[],0.6)
# --- Gu 2026
C("doi:10.5281/zenodo.25225225","Thm 1.1","theorem","T","T: (3x+1)/2 / x/2",["nontrivial cycles","local minima in least period"],"for_x_large",
 "Any nontrivial positive-integer cycle has at least 170 local minima in its least period.",[K("m_min",170,"bound","minimum local minima count")],None,False,"unknown","Needs a computation floor and auxiliary polynomial method; the approach is the Simons-de Weger/Hercher family.",["m-cycle","local minima of cycle"],[L("n-7abdb27147","cousin","note_cites")],0.7)
C("doi:10.5281/zenodo.25225225","Thm 1.2","theorem","T","T: (3x+1)/2 / x/2",["runs of odd steps k_j","arbitrary orbit"],"rate",
 "In any orbit the lengths of successive runs of odd steps grow at most like an exponential with base e^0.319658.",[K("rate",0.319658,"rate","exponential rate in exponent")],None,False,"unknown","Unrefereed Zenodo preprint; proof uses a sharp lower bound on |2^N-3^K|.",["odd-run lengths"],[],0.6)
