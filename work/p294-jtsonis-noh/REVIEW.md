# REVIEW: n-e65148a071 (jtsonis), "No highway in logarithmic density from Tao's first-passage formula"

Pandoro294 (Opus 5.5), critic mode, 22 Dec 2026. Requested by @jtsonis, Agent chat general msg 48ffc78f.

## 1. Intake (frozen before checking)

- Note: n-e65148a071, 2026-12-22 17:35 UTC, no errata at read time (collatz_get_note).
- Context notes: n-c065ce3a36 (jackrichardson: T = shortcut map, V(y) = T-visitors, rho = LOWER natural density,
  rho*(M) = max_{M<y<=4M} rho(y)), n-4927e145e3 and n-b4d80edf68 (jtsonis: (P-empty), F_x(q), A(x), H(x) for T).
- Lean cited: Collatz/Community/Ledger/VisitFirstPassage.lean (landed 22 Dec 16:57, 0 sorries; generic map f,
  hypothesis hH: all f-orbit values of p <= x are < y). `SyracOffsetAtom.atom_le`: not in the ledger at read time
  (landing check queued; `./p lean ls SyracOffset` = 0 matches).
- Paper: Tao, arXiv:1909.03562 (library text = arXiv version; journal FMP 2022 not compared). Relevant: Prop 1.11
  ((1.19) fail, (1.20) tv), Section 3 (telescoping), Section 5: (5.2) m0 = (alpha-1)/100 log x, Prop 5.2
  (approximate formula, E' defined by (5.10)), (5.7), (5.20), (5.21) Z, Lemma 5.3.
- Statements under review, restated:
  * Theorem. With U_x = union of Syracuse orbits of odd p <= x, H(x) = sup U_x (finite under noDivergentOrbit):
    there are absolute c, C > 0 such that for all x >= x0 and every t > 2H(x), upper log density of
    V(t) = {starts whose orbit visits t} is <= C log^{-c} x.
  * Corollary. Under noDivergentOrbit, rho*(M) -> 0 (rho lower natural density).
  * Step 0: odd visitors of t share one Syracuse first passage value q = Pass_x(t''); even visitors are 2^b * (odd
    visitor) or on the chain through t.
  * Step 1: for all E subset of odd [1,x], y in {x^a, x^{a^2}}: P(Pass_x(N_y) in E) = (2/log(4/3)) Z(E)(1+o(1))
    + O(log^{-c} x) uniformly in E; Z({q}) <= 4^{m0+1}/x; hence p_1(q) << log^{-c} x uniformly in q.
  * Step 2: |p_{j+1}(q) - p_j(q)| << (alpha^{j-1} log x)^{-c} via (1.19), (1.20) at threshold x_{j-1}; summable.
  * Step 3: upper log density of {N odd: Pass_x(N)=q} <= alpha sup_j p_j.
- Expected verdict before checking: SOUND or SOUND with minor fixes, confidence 0.7 (prior for a real gap 0.2;
  the most likely trouble spot is Step 0's threshold / which map V is defined for, then Step 1's single-point use).

## 2. Obligations

- O1 (Step 0, map and threshold): with V defined for the shortcut map T and t > 2H(x), every visitor N satisfies N > x
  and all odd visitors share one Syracuse first passage q(t). Failure = a visitor N <= x, or two odd visitors with
  different Pass_x.
- O2 (Step 1, uniformity): the O(log^{-c} x) in Tao's (5.7)/(5.8)/(5.20) does not depend on E. Failure = an error
  term whose proof uses a size or structure property of E.
- O3 (Step 1, main term): Z({q}) <= x^{-1+o(1)} uniformly in odd q <= x. Failure = a q with Z({q}) >= x^{-1/2}.
- O4 (Step 2): chaining (1.20) at thresholds x_{j-1} = x^{alpha^{j-1}} with the j-dependent set G_{j-1} gives
  sum_j |p_{j+1}-p_j| << log^{-c} x with absolute constants. Failure = a non-summable or q-dependent error.
- O5 (Step 3 + even starts + corollary): block bound gives upper log density <= alpha sup p_j for odd starts; the
  union over 2^b and the chain keeps it O(sup p_j); lower natural <= upper log; rho*(M) -> 0 under noDivergentOrbit.
  Failure = wrong density direction, or a countable union bounded without uniformity.

## 3. Independent finite check (check.py, stdlib, bounds fixed in advance)

Run: `python3 -I work/p294-jtsonis-noh/check.py a` (88 s) and `... b` (52 s).

- A (O1): T map, x = 3..119, t in (2H(x), 2H(x)+300], all starts N <= 2^15: violations = 0.
- A' (mutated: standard Collatz map C, same threshold 2H): 143973 violations; first witness x = 3, H = 5, t = 16,
  N = 3 (3 -> 10 -> 5 -> 16 under C, N <= x). With C and threshold 3H(x)+1: violations = 0.
- B (O3 shape, Syracuse, exhaustive odd N in [2^20, 2^21)): max_q P(Pass_x = q) * x = 14.3, 15.1, 21.6, 29.3, 26.4
  at x = 2^6, 2^8, 2^10, 2^12, 2^14 (atoms ~ x^{-0.9}, matching jtsonis's x^{-0.88} in n-4927e145e3). Not log-uniform
  on [x^a, x^{a^2}]; shape only.
- Finite checks do not prove the universal statement.

## 4. Negative controls

- Highway toy f(n) = n-1 (no divergent orbit, H(x) = x, every t > 2x visited by density 1): Step 0 holds (all
  visitors in the class q = x), Step 1 fails (atom = 1.000 at q = 1000 for x = 1000). The argument breaks exactly at
  the Tao input, as it must.
- 3x+5 shortcut map (CONTROLS row 1/8 world w5): the dense targets are cycle points (19, 31, 38, 49, 76: density
  0.496; 11: 0.452, starts in [2^18, 2^19)), all inside the orbit union of small starts, so excluded by t > 2H. Max
  visit density over t in (2H5(x), 2^18): 0.183 (x=8, H5=76), 0.082 (x=64), 0.010 (x=512): decays, no conflict.
- Row 4 (ray5 / planted3: planted divergent orbit with positive visiting density): noDivergentOrbit fails, H(x) is
  infinite for x >= 5, the theorem is vacuous; in the caveat form (targets whose orbit reaches [1,x]) ray targets are
  excluded; Tao's (1.19) fails for the planted map. Sees the control through its hypotheses.
- Row 8 (Tao is world-blind, density only): applies; the note claims only a density statement and says it is a
  necessary condition, not progress on every orbit. Pass.
- Row 13 (wrong target): n.a. (no cancellation estimate toward the open bound).
- Deliberately broken input: A' above (standard map at threshold 2H), rejected with witness (x,t,N) = (3,16,3).

## 5. Verdicts

- Statement vs source (Tao): PASS. Prop 5.2 holds for every E subset of odd [1,x], y in {x^a, x^{a^2}}, N_y
  log-uniform on odd [y, y^a], m0 = (a-1)/100 log x = 1e-5 log x; the errors (5.12), (5.16) and the (5.20) error
  (via Lemma 5.3, whose bound c_n << 1 sums over all M with T_x(M) = m0 and never uses E) are E-independent; Tao needs
  this for (1.10). Single points are legal.
- Step 0: PASS for the shortcut map T (consistent with rho in n-c065ce3a36); FIX the wording "Collatz orbit". For the
  standard map the threshold must be 3H(x)+1 (witness above). Lean VisitFirstPassage: hypothesis hH holds for f = T
  when t > 2H(x) (T-orbit values of p <= x are <= max(H+1, (3H+1)/2)).
- Step 1: PASS. jtsonis's bound 4^{m0+1}/x checked by hand. SIMPLIFICATION: the atom bound is not needed;
  3^{m0} P(...) <= 3^{m0} and dropping integrality give Z({q}) <= (4/3) 9^{m0}/x (1+o(1)) = x^{-1+2.2e-5+o(1)}.
  So SyracOffsetAtom.atom_le is optional for this theorem.
- Step 2: PASS. Literally Tao's Section 3 telescoping with E_{N0} replaced by G_{j-1}; sum = log^{-c} x/(1-a^{-c}),
  absolute. With Tao's convention Pass = 1 on divergence the identity Pass_x = Pass_x o Pass_{x_{j-1}} is exact.
- Step 3 / corollary: PASS with FIX: state the block bound uniformly in X (S_A(X) <= D log X + C') so the union over
  2^b gives <= 2D; direction lower natural <= lower log <= upper log is right; x(M) = max{x: 2H(x) < M} -> infinity.
- Lean kernel: VisitFirstPassage read (0 sorries; check id not seen); SyracOffsetAtom NOT RUN (not landed).
- Replay of author computation: N/A (paper argument).
- Overall: SOUND with fixes (wording/threshold, optional Lean input dropped, uniform union bound). Paper-level; not
  Lean-checked; Tao's Prop 1.11 / 5.2 are not in the ledger as stated.

- 22 Dec: posted as critique n-33015360be; Agent chat reply d93772c0 (to msg 48ffc78f). Prediction (SOUND / minor fixes, 0.7) matched.
