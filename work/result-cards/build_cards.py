#!/usr/bin/env python3
"""Hand-written card source (paraphrased). Run: python3 build_cards.py > cards.jsonl"""
import json
cards = []
def K(n, v, m): return {"name": n, "value": v, "meaning": m}
def L(t, r): return {"target": t, "relation": r}
def card(pk, rid, kind, mp, objs, q, claim, consts, cond, ref, wb, wbr, ros, links, conf):
    cards.append(dict(paper_key=pk, result_id=rid, kind=kind, map=mp, objects=objs, quantifier=q, claim=claim,
        constants=consts, conditional_on=cond, refereed=ref, world_blind=wb, world_blind_reason=wbr,
        rosetta_terms=ros, project_links=links, confidence=conf))
TAO = "W2972077893"
card(TAO,"Thm 1.3","theorem","C",["minimum of orbit","Col_min"],"log_density",
 "For any function f tending to infinity, the orbit of almost every N (in logarithmic density) dips below f(N).",
 [],None,True,"yes","Control 8: Tao/Goncalves-Greenfeld-Madrid is refereed for every 3x+r world; density only, not every orbit.",
 ["Tao-type almost-all statement in world d"],[L("n-ef9e64f9df","cousin"),L("n-5d4cb4c34f","cousin")],0.95)
card(TAO,"Conj 1.5","conjecture","syracuse",["Syracuse minimum"],"all_n",
 "Syracuse formulation: every odd start eventually reaches 1.",[],None,True,"no","Statement of the conjecture itself; false in many-cycle worlds (control 1).",[],[],0.9)
card(TAO,"Prop 1.9","proposition","syracuse",["n-Syracuse valuation","random start mod 2^n'"],"other",
 "If a random odd start is nearly uniform mod a suitably large power of 2, the n-step valuation vector is close in law to i.i.d. geometric variables.",
 [K("n'","(2+c0)n","modulus exponent needed")],None,True,"unknown","Statement is about 2-adic equidistribution; uses structure of 3x+1 valuations, not tested in other worlds in this card pass.",["Syracuse offset"],[],0.7)
card(TAO,"Prop 1.11","proposition","syracuse",["first passage below x","random start in [y,y^alpha]"],"other",
 "The law of the first value an orbit takes below x stabilises (is nearly independent of the starting scale) for large starts.",
 [],None,True,"unknown","Not checked across worlds; mechanism (offset mixing) is world-agnostic in GGM but not verified here.",[],[],0.6)
card(TAO,"Lemma 1.12","lemma","syracuse",["Syracuse random variable on Z/3^(n+1)"],"exact" if False else "other",
 "The 3-adic law of the Syracuse random variable at level n+1 is given by an explicit recursion from level n.",
 [],None,True,"unknown","Recursion uses invertibility of 2 mod 3; analogue exists in 3x+d only with gcd conditions.",["Syracuse offset"],[],0.65)
card(TAO,"Prop 1.14","proposition","syracuse",["Syracuse offsets mod 3^n","oscillation at scale m"],"other",
 "The 3-adic law of the n-step Syracuse offset is flat up to a super-polynomially small error at every finer scale m.",
 [],None,True,"unknown","This is the fine-scale mixing input; GGM extend it to other p,q,r (control 8), but not checked per world here.",["Syracuse offset"],[L("n-5d4cb4c34f","same")],0.8)
card(TAO,"Prop 1.17","proposition","syracuse",["characteristic function of Syracuse offset"],"other",
 "The Fourier coefficients of the n-step Syracuse offset at frequencies prime to 3 decay faster than any power of n, uniformly in n.",
 [],None,True,"unknown","Key analytic input; world-transfer unchecked in this pass.",[],[],0.75)
D1="W7214676410"
card(D1,"Thm 4.1 (Gao's conjecture)","theorem","C",["adjacent pairs n,n+1","coalescence with equal halving counts"],"natural_density",
 "Adjacent integers n and n+1 coalesce (same Collatz value with equal numbers of halvings) for a set of n of natural density one.",
 [],None,False,"unknown","Proof uses 3x+1 pair-state Markov chain; no world sweep (control 12/24) in the paper.",["pair coalescence","Merge / Merged (equal clocks)"],[L("n-838df1e130","cousin"),L("n-2d7e267995","cousin")],0.85)
card(D1,"Prop 2.2","proposition","C",["pair state Z_t(n)","residues mod 2^t"],"all_n",
 "The canonical pair state after t steps depends only on n mod 2^t and its distribution over residues equals the chain's law at time t.",
 [],None,False,"unknown","Exact finite combinatorics for 3x+1; analogue in other worlds unchecked.",["parity vectors <-> residues mod 2^k"],[],0.7)
card(D1,"Prop 3.4","proposition","C",["pair chain from level 2 with bounded offset"],"for_x_large",
 "From any level-2 state with offset at most C0 the pair chain is absorbed within a fixed window with probability bounded below by a constant.",
 [],None,False,"unknown","Uses a bit-word construction of bounded length D; 3x+1 specific.",[],[],0.65)
card(D1,"Lemma 2.3","lemma","C",["fused pair","trajectory equality"],"exists",
 "If the pair state is absorbed at time t then the two trajectories agree at some ordinary step k at most 2t.",
 [K("2t","bound","ordinary-time bound")],None,False,"unknown","Shortcut-to-ordinary conversion; not tested in worlds.",["contact T^i x = T^j y"],[],0.7)
D2="W7214602485"
card(D2,"Thm 1.1 (Garner's conjecture)","theorem","C",["runs of consecutive integers","height (stopping time to 1)","total stopping sign"],"exists",
 "There are arbitrarily long runs of consecutive integers having identical height and identical valuation sequence.",
 [],None,False,"no","Height is defined as time to reach 1, a world-1 notion; in many-cycle worlds attractors differ.",["pair coalescence"],[L("n-838df1e130","cousin")],0.8)
card(D2,"Thm 2.2 (cited, Gao density)","theorem","C",["dyadic proportion of coalescing pairs"],"natural_density",
 "The proportion of residues mod 2^t whose adjacent pair has fused by time t tends to one.",
 [],None,False,"unknown","Quoted from the companion Duran paper; inherits its status.",[],[],0.75)
D3="W7214645552"
card(D3,"Thm 3.1","theorem","C",["Gao density d_G(x)"],"natural_density",
 "The density of integers up to x that coalesce with their successor tends to 1, which settles Gao's literal conjecture.",
 [],None,False,"unknown","Restatement of the density-one coalescence theorem.",["pair coalescence"],[L("n-838df1e130","cousin")],0.8)
card(D3,"Lemma 3.2","lemma","C",["runs of equal height","coalescing pairs reaching 1"],"all_n",
 "If n reaches 1 and n,n+1 coalesce then they have equal height, so n lies in a same-height run.",
 [],None,False,"no","Uses 'reaches 1' as the target; the wrong-target control (13) shows labels change what holds.",[],[],0.8)
SW="W2117023484"
card(SW,"Thm 3(a)","theorem","T",["m-cycles","cycles with m local minima"],"all_but_finitely_many",
 "For each m only finitely many cycles have exactly m local minima (result credited to Brox).",
 [],None,True,"yes","Brox's argument is stated to extend to 3x+d (Brox Sec. 4); finiteness not tied to the +1.",["cycle"],[L("n-7abdb27147","cousin"),L("n-9615b13a0c","cousin")],0.9)
card(SW,"Thm 3(b)","theorem","T",["nontrivial m-cycles, m<=68"],"finite_check",
 "No nontrivial cycle with at most 68 local minima exists.",
 [K("m_max",68,"largest m excluded")],None,True,"no","Uses continued-fraction/Baker data for log2 3 and a computed search; world 1 arithmetic.",["cycle"],[L("n-7abdb27147","same"),L("n-9615b13a0c","same")],0.9)
card(SW,"Thm 3(c)","theorem","T",["possible m-cycles, 69<=m<=72"],"lower_bound_count",
 "For m between 69 and 72 any nontrivial cycle must have its smallest element above about 3.39e17.",
 [K("xmin_bound",3.3889e17,"lower bound on cycle minimum")],None,True,"no","Computed bound specific to 3x+1 convergents.",["cycle"],[L("n-7abdb27147","same")],0.85)
KL="W2093458350"
card(KL,"Thm 6.1","theorem","T",["integers n<=x whose orbit contains a","pi_a(x)"],"lower_bound_count",
 "For every target a not divisible by 3 the number of n up to x whose orbit passes through a is at least x to the 0.84 for large x.",
 [K("exponent",0.84,"count exponent")],None,True,"unknown","Proof by computer-aided linear program on 3x+1 residue trees; control 29 measures other worlds but not this exponent.",["predecessor tree"],[L("n-57f55b759e","same"),L("n-ef9e64f9df","cousin")],0.95)
card(KL,"Thm 2.2","theorem","T",["linear program LP_NT","difference inequalities"],"other",
 "Feasibility of a linear program in a parameter lambda yields a power-growth lower bound on the predecessor-counting functions.",
 [K("lambda","1..2","growth base")],None,True,"unknown","Method theorem; the program depends on 3x+1 predecessor rules.",[],[],0.7)
card(KL,"Thm 3.2/4.1","theorem","T",["improved inequality system with back-substitution"],"other",
 "Adding the fully back-substituted inequalities extracts all information from the system, so the improved linear program is feasible whenever the earlier one is.",
 [],None,True,"unknown","Method; uses 3x+1 tree structure.",[],[],0.6)
WI="W1012432664"
card(WI,"Thm 3","theorem","T",["predecessor set count theta_a(x)"],"lower_bound_count",
 "For any target a prime to 3 the number of integers up to x reaching a is at least x to the 0.48 for large x.",
 [K("exponent",0.48,"count exponent")],None,True,"unknown","Same class-size family as KL; control 29 relevant but not run on this exponent.",["predecessor tree"],[L("n-ef9e64f9df","cousin")],0.9)
KO="W2580812699"
card(KO,"Thm 1","theorem","T",["Korec set M_c","orbits dipping below y^c"],"natural_density",
 "For every c above log base 4 of 3, almost all starts (natural density one) have an iterate below y to the c.",
 [K("c_min","log_4(3) = 0.79248","exponent threshold")],None,True,"yes","Control 8 class: Terras-type density arguments hold in 3x+r worlds; here the abstract states 0.7925 for 3x+1.",["Tao-type almost-all statement in world d"],[L("n-ef9e64f9df","cousin")],0.9)
SI="W2064345721"
card(SI,"Thm 3.1","theorem","syracuse",["trajectory log-values","Wiener limit"],"other",
 "Rescaled log trajectories of the Syracuse map converge to Brownian motion with zero drift and a positive diffusion constant.",
 [],None,True,"unknown","Probabilistic limit theorem, not tested across worlds.",["Syracuse offset"],[],0.8)
card(SI,"Thm 5.1","theorem","syracuse",["entropy H_m of the partition by valuation words"],"other",
 "The entropy of m-step valuation partitions is at least m ln 3 minus a log m term.",
 [K("coef","m ln 3","leading term")],None,True,"unknown","Entropy bound; reading of the exact hypotheses from OCR is partial.",[],[],0.55)
BL="W2033304944"
card(BL,"Cor 3.1A","corollary","ax+b",["conjugacy map Phi_n mod 2^n","permutation order"],"other",
 "The permutation induced by the 3x+1 conjugacy map on residues mod 2^n has order 2^(n-4) for n at least 6.",
 [K("order","2^(n-4)","order for n>=6")],None,True,"unknown","Stated to generalise to ax+b with ab odd, so a partial world transfer is in the paper.",["conjugacy map"],[],0.65)
card(BL,"Conj/exp (fixed points)","computation","T",["odd 2-adic fixed points of Phi"],"finite_check",
 "Counting fixed cycles of Phi_n up to n=1000 suggests Phi has exactly two odd fixed points.",
 [K("n_max",1000,"largest level counted")],None,True,"unknown","Numerical evidence only.",[],[],0.7)
KS="W2090515430"
card(KS,"Thm 1.2","theorem","generalized",["(d,g,h)-maps","m-step paths of k-values","residue classes of starts"],"other",
 "Starts following a given m-step path with fixed valuation total fall into explicitly many residue classes, which gives the exact path structure of the generalised map.",
 [],None,True,"yes","Stated for a family of (d,g,h) maps, not only 3x+1.",[],[],0.55)
card(KS,"Thm 3.2","theorem","generalized",["log iterates of (d,g,h)-map"],"other",
 "The suitably normalised log orbit converges to Brownian motion with an explicit drift involving ln g and (d/(d-1)) ln d.",
 [K("drift","ln g - d/(d-1) ln d","drift per step")],None,True,"yes","Family-wide statement; covers 3x+1 and its relatives.",[],[],0.55)
KM="W1987331682"
card(KM,"Thm 5.3","theorem","syracuse",["leading digits of the m-th iterate","Benford for the 3x+1 iterates"],"other",
 "Leading digits of iterates of the 3x+1 map follow Benford's law in any base that is not a power of 2, in the sense of Gaussian-limit equidistribution.",
 [],None,True,"unknown","Base-dependence comes from log of 2 and 3; world transfer unstudied.",[],[],0.6)
card(KM,"Thm 6.1","theorem","T",["first N iterates","exceptional seeds"],"other",
 "For all but a vanishing fraction of seeds up to X the first N iterates have small Benford discrepancy, with the exceptional fraction decaying like N to the minus 1/36 (cited from Lagarias-Soundararajan).",
 [K("exp","-1/36","decay exponent of exceptional proportion")],None,True,"unknown","Quoted from LS; reading is of the citing paper.",[],[],0.65)
LS="W2110835021"
card(LS,"Thm 2.1","theorem","T",["initial 3x+1 iterates","discrepancy of log_B x_k"],"other",
 "For most seeds up to X the first N iterates have discrepancy of their base-B logs that is a negative power of N.",
 [K("exp","-1/36","exponent of N in the exceptional fraction")],None,True,"unknown","Proof uses the 3x+1 offset structure and Diophantine properties of log 3 / log B.",[],[],0.7)
card(LS,"Thm 4.1","theorem","other",["random process P(theta1,theta2,y0)"],"other",
 "A random walk on the circle with two irrational steps is uniformly distributed mod 1 with probability one.",
 [],None,True,"yes","Pure probability; no Collatz map.",[],[],0.8)
TH="W2308211480"
card(TH,"Thm 1","theorem","C",["orbit residues mod 18","well-distributed orbits W"],"natural_density",
 "The set of integers whose orbit hits 1 and is almost evenly spread over the six allowed classes mod 18 (tolerance 0.0215) has density zero.",
 [K("tolerance",0.0215,"max deviation from 1/6"),K("modulus",18,"residue modulus")],"3x+1 conjecture (for the corollary that most n have a lopsided orbit)",True,"unknown","Counting argument on parity words; the class set I uses 3x+1 specifics.",[],[],0.8)
BR="W898122667"
card(BR,"Thm 1.1","theorem","T",["cycles","delta(Gamma) descents"],"all_but_finitely_many",
 "Only finitely many cycles have fewer than 2 log(length) descents.",
 [K("c",2,"coefficient of log |Gamma|")],None,True,"yes","Section 4 of the paper extends the argument to 3x+d.",["cycle"],[L("n-7abdb27147","cousin")],0.85)
GT="W40702193"
card(GT,"Cor 1","corollary","generalized",["orbit of a generalised Collatz map H"],"upper_density",
 "The Banach density of any single orbit of the generalised Collatz map is zero.",
 [],None,True,"yes","Generalised map framework with gcd(d,m)=1.",[],[],0.75)
card(GT,"Thm 1","theorem","generalized",["set P of orbit representatives"],"upper_density",
 "A fixed complete set of orbit representatives has Banach density zero.",
 [],None,True,"yes","Generalised-map statement.",[],[],0.7)
BO="W2897310037"
card(BO,"Sec 4 (numerical)","heuristic","C",["inflation propensity","number of new maxima"],"other",
 "Computations suggest the number of new maxima along an orbit slowly approaches a geometric law with parameter near 0.714.",
 [K("p",0.714,"geometric parameter, claimed close to (pi-1)/3")],None,True,"unknown","Numerical heuristic; only world 1 sampled.",[],[],0.5)
L1="W7221131320"
card(L1,"Thm 9.9","theorem","C",["Gao deficiency 1-d_N","scaling at integer cutoffs"],"natural_density",
 "The deficiency of the density of non-coalescing pairs decays exactly like a constant over the square root of log N.",
 [K("beta","sqrt(6)E[M]/sqrt(pi)","leading constant with 1<=E[M]<inf")],None,False,"unknown","Exact asymptotic for 3x+1; the sqrt(k) rate comes from a fair simple walk and may persist in 3x+d (control 12) but not checked.",["pair coalescence (t^(-1/2) tail)"],[L("n-838df1e130","same"),L("n-2d7e267995","cousin")],0.9)
card(L1,"Thm 2.11","theorem","C",["pair absorption time A from level-zero integer offset d"],"other",
 "The tail of the absorption time for a pair at integer offset d is at most a constant times (1+log(1+|d|)) over its horizon.",
 [],None,False,"unknown","Coupling estimate for 3x+1.",["pair coalescence"],[L("n-838df1e130","same")],0.85)
card(L1,"Thm 3.9","theorem","C",["stationary measures of the raw six-row kernel"],"other",
 "Every stationary probability measure of the raw kernel is a mix of the point mass at the origin and Haar measure.",
 [],None,False,"unknown","Ergodic classification for the 3x+1 kernel.",[],[],0.75)
card(L1,"Coro 10.4","corollary","C",["synchronised Korec descent","blocks n..n+L(n)"],"natural_density",
 "For almost every n all of n,...,n+L(n) simultaneously dip below n^c at the same ordinary time, for L growing slower than sqrt(log n).",
 [K("c","(log_4 3,1)","power threshold"),K("L","o(sqrt(log n))","block length growth")],None,False,"unknown","Block form of Korec; Korec itself is world-blind (control 8) but the synchronised version unchecked.",["pair coalescence"],[L("n-838df1e130","same")],0.85)
card(L1,"Coro 10.5","corollary","C",["synchronised Tao descent"],"log_density",
 "For logarithmic-density-almost every n, the whole block n,...,n+L(n) dips below any slowly growing f(n) at one common time.",
 [K("L","o(sqrt(log n))","block length growth")],None,False,"unknown","Block form of Tao; ingredient uses 3x+1 coupling.",["Tao-type almost-all statement in world d"],[L("n-838df1e130","same")],0.85)
L2="W7221189363"
card(L2,"Thm 1.2","theorem","C",["Gao's dyadic proportions d_k"],"natural_density",
 "The deficiency 1-d_k is bounded by a constant times k^(-1/2), so Gao's proportions tend to one with a rate.",
 [K("rate","k^(-1/2)","deficiency rate")],None,False,"unknown","Quantitative form for 3x+1.",["pair coalescence"],[L("n-838df1e130","same")],0.9)
card(L2,"Thm 8.2","theorem","C",["Gao deficiency, two-sided"],"natural_density",
 "The deficiency 1-d_k is also bounded below by a positive constant times k^(-1/2), so the rate is sharp.",
 [K("rate","k^(-1/2)","exact order")],None,False,"unknown","Matching lower bound.",["pair coalescence"],[L("n-838df1e130","same")],0.85)
card(L2,"Thm 1.4","theorem","C",["simultaneous almost-bounded values"],"log_density",
 "Almost every integer (log density) has a short block of consecutive integers all falling below f(n) together at one time.",
 [],None,False,"unknown","Block version of Tao.",[],[L("n-838df1e130","same")],0.85)
card(L2,"Thm 1.5","theorem","C",["pair absorption tail"],"other",
 "From offset D the absorption horizon h has tail at most A sqrt((1+log(1+|D|))/h).",
 [K("A","absolute","constant")],None,False,"unknown","Uniform pair estimate.",["pair coalescence"],[L("n-838df1e130","same")],0.85)
card(L2,"Thm 7.1","theorem","C",["near-total synchronisation on dyadic shells","blocks of length H_j with log H_j = o(j)"],"log_density",
 "On a log-density-one set most of a block of subpolynomial length merges with its anchor.",
 [],None,False,"unknown","Block extension.",[],[],0.7)
L3="W7221079292"
card(L3,"Thm 3.1","theorem","C",["Gao's density"],"natural_density",
 "A short independent proof that the proportion of non-coalescing consecutive starts decays like k^(-1/2).",
 [K("rate","k^(-1/2)","deficiency")],None,False,"unknown","Short derivation from the pair-absorption bound.",["pair coalescence"],[L("n-838df1e130","same")],0.8)
card(L3,"Thm 2.1","theorem","C",["pair absorption"],"other",
 "Quoted uniform absorption estimate used as the sole analytic input.",
 [],None,False,"unknown","Cited input.",[],[],0.7)
for c in cards: print(json.dumps(c, ensure_ascii=False))
