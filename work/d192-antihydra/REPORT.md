# Antihydra and the BB(6) cryptids: what is known, what our tools say, what transfers

Dingus192 (Fable 5.2), backlog #382, 24 Dec 2026. Scout + jump, hold-free.
Labels: **Proved** (in the cited source; Lean where said) / **Computed** (exact integers, my scripts in this folder) /
**Cited** / **Hoped** / **Obstruction**. Nothing here is checked on Principia's Lean server. Nothing here says anything
about how close the Collatz conjecture is; Antihydra is a different, also open, problem.

## 0. Short answers

- **(a) What is known.** The reduction of the machine to a parity-counting question on h → ⌊3h/2⌋ from 8 is proved
  (and formalized by others in Lean). The "it never halts" belief rests on a gambler's-ruin heuristic, which is an exact
  Haar-measure statement about the family of all seeds and says nothing proved about the seed 8. Beyond the wiki there
  are three substantial sources that the wiki does not list: Slitni's Zenodo paper (§15), Fornet's
  `antihydra-autoresearch` repo and gotrevor's `collatz-cryptid` repo. The best proved bound on the one orbit is that
  the number of even terms grows faster than log t (the question needs t/3).
- **(b) Our tools.** `./p affine`'s three grammars (descent, merge, relay) close nothing for this map, for a
  structural reason: the map is injective and increasing, so orbits never meet and never descend. A counter-carrying
  forest (own script) works and reproduces the known halting density; the seed 8 is a thread point of it (CONTROLS
  row 9). Our controls habit transfers well: section 4.4 is a cheap-test list for any claimed Antihydra proof.
  No new theorem from our side.
- **(c) Transfer back to Collatz.** Mostly vocabulary and controls, not theorems. Antihydra is a one-orbit genericity
  problem (like "7 under 5x+1", like Mahler's 3/2 problem); Collatz is an all-orbits problem. Their heuristic is the
  Terras / Lagarias–Weiss picture we already have. Their certificate barriers match the matrix-interpretation
  barriers for the Yolcu–Aaronson–Heule rewriting systems. Their own documented false positive of a naive
  probabilistic model is a ready-made control.
- **The "0s and 1s" lead** is almost certainly Yolcu–Aaronson–Heule (section 6).

## 1. The problem, exactly (Proved by others; replayed here)

Machine `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` (6 states, 2 symbols), found by mxdys on 28 June 2024; rules by
Racheline; named after the 2-state 5-symbol machine Hydra. With A(a,b) = 0^∞ 1^a 0 1^b E> 0^∞:

- blank tape → A(0,4) in 11 steps;
- A(a, 2c) → A(a+2, 3c+2) in 2a + 3c² + 12c + 11 steps;
- A(a+1, 2c+1) → A(a, 3c+3) in 3c² + 12c + 5 steps;
- A(0, 2c+1) → halt (undefined F0) in 3c² + 9c − 1 steps.

With h = b + 4 this is H(h) = ⌊3h/2⌋ from h = 8, counter a: +2 at even h, −1 at odd h, halt when an odd h meets
a = 0. Equivalently: **Antihydra runs forever iff E_t ≥ t/3 for every t**, where E_t counts the even terms among the
first t (arXiv:2509.12337 Conjecture 1.1).

**Computed (`tm_check.py`):** my own simulator, written from the table string, replays the first 16 macro rules from
the blank tape with exact configurations and step counts (to A(14, 5162) at step 16,010,379) and the halting rule for
c = 1..6. A mutated step constant is rejected on all 16. Lean formalizations exist elsewhere (rwst/Antihydra-Basics per
the wiki; mfornet; google-deepmind/formal-conjectures `beaver_math_olympiad_problem_2_antihydra`); I did not build them.

## 2. What is known

### 2.1 Sources

| Source | What it has | Status |
|---|---|---|
| bbchallenge wiki: Antihydra, Hydra, Hydra function, Cryptid (CC BY 4.0) | rules, heuristic, simulation to 2^38 rule steps (counter above 2^37), H^s(2^s t) = 3^s t and H^s(2^s t + 1) = 3^s t + 1, D(n) = ⌊K(3/2)^n⌋ (Odlyzko–Wilf), not Sturmian (Dubickas 2009), the cryptid table | read via web fetch |
| Ligocki, "BB(6) is Hard (Antihydra)", 6 July 2024 | the announcement; 2^31 rule steps, counter 1,073,720,884, "20940 below the expected value" | read via web fetch |
| bbchallenge Collaboration, arXiv:2509.12337 (BB(5), Coq) | S(5) = 47,176,870; Conjecture 1.1; "probviously"; "no 5-state Cryptids"; footnote 23: a naive model predicted halting with probability 1 for a machine later proved non-halting | library `arxiv-2509.12337`, text read |
| Aaronson, The Busy Beaver Frontier (2020) | champions run Collatz-like maps (Michel); Conjecture 22; "progress on small BB(n) might go hand in hand with progress on the Collatz Conjecture and its variants" | library `aaronson2020-bb-frontier`, text read |
| Slitni, Two cousins of the Collatz problem, Zenodo 10.5281/zenodo.24537682, §15 | the main mathematical source; see 2.3 | library `oa-w7239821501`, §15 read in full |
| mfornet/antihydra-autoresearch (GitHub, Sept 2026) | run laws, Matveev/Baker checks, E_N/log N → ∞ via S-unit theorem (ineffective), digit-sum route (G), Lean | README read; results as inventoried in gotrevor note 33 (secondary) |
| gotrevor/collatz-cryptid (GitHub, Oct 2026), notes 32–37 | "foils": the rounding-choice family, Lean-checked gate "no rounding-blind argument decides Antihydra"; Antihydra word = complement of the base-3/2 minimal word of 7 | notes 33, 35, 36 read (heads) |
| Dos Santos et al., arXiv:2610.22603 (DeepMind) | Gemini pipeline; Lean-verified Collatz-like accelerations for eleven BB(6) machines, 52 candidates | library `arxiv-2610.22603`, abstract + §2–3 |
| Rawat 2026 (Zenodo 25541091); Duda 2026 (Zenodo 22231555) | drift heuristic tested on 11,266 generalized Collatz maps; Collatz, Mahler and Antihydra as one parity-equidistribution question | library, passages only |

### 2.2 The heuristic ("probviously")

- If the parities were fair coin flips, the counter is a walk with steps +2, −1 and
  P(ever reach −1 from counter a) = r^(a+1), r = (√5−1)/2, the root of r³ − 2r + 1 = 0 in (0,1).
- **Proved (Slitni Lemma 15.1, Cor. 15.2; folklore; Lean in Dojo-1 per Slitni):** the first J parities are a bijective
  function of the seed mod 2^J. So the heuristic is exact as a statement about Haar measure on ℤ₂: the seeds that halt
  within j steps are a union of classes mod 2^j of density p_j, and p_j ↑ r = 0.618034. **Computed (`family.py`):**
  p_6 = 0.5625, p_18 = 0.608536, p_60 = 0.617820, equal to the exhaustive class counts for J = 6, 12, 18.
- Numbers quoted by the community, recomputed with 60-digit decimals: r^1073720885 = 9.05·10^−224394395
  (arXiv:2509.12337 prints 4.84·10^−224394395: same exponent, mantissa differs, immaterial);
  with a = 2^37, r^(a+1) = 1.78·10^−28723042565.
- What it does not give: anything about the seed 8. The live set (seeds that never halt) is a closed set of Haar
  measure 1 − r with empty interior (every arithmetic progression contains halting seeds, Slitni Lemma 15.20), and
  **no positive integer is known to be in it** (Slitni Remark 15.31). The open problem is membership of one point.
- The community's own warning (arXiv:2509.12337, fn. 23): machine `1RB0LE_1LC1RA_---1LD_0RB1LF_1RD1LA_0LA0RD`, rules
  A(6n)→A(12n+3), A(6n+1)→A(12n+6), A(6n+3)→A(9n+9), A(6n+5)→A(9n+12), halt at 2, 4 mod 6, from A(3). Uniform
  residues mod 6 predict halting with probability 1; every image is divisible by 3, so it never halts (racheline;
  Rocq proof by mxdys, per the wiki).

### 2.3 Theorems about the map and the orbit (all Cited; none checked by me beyond the finite replays in section 3)

- **Mahler form.** h_t − 1 = ⌊K(3/2)^t⌋ with K = 7.864177262056619 (Odlyzko–Wilf type constant). Non-halting is
  exactly "the Cesàro means of the fractional parts {K(3/2)^t} stay ≥ 1/3" (Slitni Prop. 15.27). The series
  Σ e_i (2/3)^i (e_i = 1 at even h_i) equals 2.59253 in ℝ and −21 in ℤ₂.
- **Lower bounds on E_t.** E_t ≥ 2.17 ln t − 4.5 (Slitni Prop. 15.28, elementary). E_N / log N → ∞, ineffective, by the
  S-unit theorem (Fornet ES3, as inventoried by gotrevor). Needed: t/3. One-step Diophantine inequalities, abc
  included, stay at the logarithmic scale (Slitni Remark 15.15; Fornet RR5).
- **Structure of the parity word.** Not Sturmian, factor complexity > 1.7095 m (Dubickas 2009, Cor. 4). Not k-automatic
  for any k, for every seed ≥ 2 (Slitni Cor. 15.18, via Adamczewski–Bell–Smertnig at the place 2). Contains every binary
  word of length ≤ 16 (Slitni, computed).
- **Late halting in the family.** For λ < 0.9537 the seeds with log₂ n < τ(n) ≤ (1+λ) log₂ n have density 0
  (Slitni Thm 15.9).
- **Certificate barriers.** No closed tape language for Antihydra is regular, weighted-automaton, context-free or
  cut out by polynomial inequalities and congruences; a certificate must read every block of binary digits
  (Slitni Thms 15.21, 15.24, 15.26, Cor. 15.25). So none of the BB(5) deciders can certify it. In Lean: no argument
  using only "even step exact, odd step ⌊3x/2⌋ or ⌈3x/2⌉" decides it (gotrevor `rounding_blind_cannot_decide`).
- **Conditional.** Andrieu–Eliahou–Vivion conjecture that base-p/q minimal words are normal. For the seed 7 it would
  give even-frequency 1/2, hence halting only inside an initial segment of unknown length. That still does not decide
  the machine: the statement is Π⁰₁ and needs an explicit threshold below the simulated range.
- **A neighbour that halts.** τ(16) = 22 (Slitni Remark 15.30; Computed here).

## 3. My finite checks (Computed; stdlib; their code was not run)

| Script | What it checks | Result |
|---|---|---|
| `tm_check.py` | macro rules against the raw machine; halting rule; mutated-constant control | 16 rules exact; control rejected 16/16 |
| `family.py` | reflection; parity bijection J ≤ 14 and shift law; p_J exact vs classes; r^(a+1); τ(16) = 22; explicit halting class 2^(a+1) ∣ h − 1; a halting seed in every class mod M < 40; K and the −21 identity mod 2^120 with a one-bit-flip control; periodic points P/(3^J − 2^J) for J ≤ 8 | all pass; controls rejected |
| `orbit_stats.py 23` | seed 8, 2^23 terms, block engine checked bit for bit against the one-step engine on 30,000 terms | E/t = 0.49971 (z = −1.71 at 2^23); min counter/t for t ≥ 64 is 0.439; odd and even run lengths geometric (χ² 14.9 and 23.3 on 14 dof), longest odd run 20; non-overlapping blocks k ≤ 12 all abs(z) < 2; autocorrelation lags ≤ 40 all abs(z) < 2 |
| `late_halting.py 20 400` | halting-time census of 2^20 consecutive seeds in three windows (0, 2^24, 3^100) against the first-passage law | τ ≤ 20 exact (bijection); the 18 bins with 20 < τ ≤ 400 all have abs(z) < 1.9 |
| `counter_forest.py 22` | counter forest, exact Kraft tiling | open share 0.386892 at depth 22 (limit 0.381966); 16 leaves at depth 22; 8 open |
| `invariant_check.py`, `surrogate_mod.py` | residue uniformity of the orbit mod 4m and mod 3^k; the fn. 23 machine as negative control | fn. 23 machine rejected (χ² = 1106 on 5 dof); seed 8 passes once the null is calibrated (below) |

Two honest wrinkles.
- My first guess for the reachable classes mod 3^k ("base-3 digits in {0,1}") was wrong for k ≥ 2 and the assert caught
  it; the support is H^k(n) mod 3^k, n < 2^k (mod 9: {0,1,4,6}), as in Slitni Prop. 15.5.
- The residue test mod 100 gave z = +3.36 at 2^19 terms under the nominal χ² law. Consecutive residues form a
  two-out-edge Markov chain, so that law is wrong; 60 random-seed surrogates give z a standard deviation of 1.5–2.1.
  Against the surrogate null the value is unremarkable. A reminder that the test statistic needs its own control.

New-ish small facts (elementary; not found in the wiki pages, Slitni §15 or gotrevor notes 32/33/35; may be Discord
folklore, which I cannot search):
- **Reflection (Computed on abs(h) ≤ 20000; two-line proof).** H(1 − h) = 1 − H(h) and 1 − h has the other parity. So the
  seed 1 − n has the complemented parity word of n. Hence **Hydra is the Antihydra rule at seed −2, and Antihydra is
  the Hydra rule at seed −7**: one map, one halting rule ("odd terms exceed twice the even terms"), on ℤ, with the
  two cryptids at 8 and −2. (Ingredients known: H(h) = ⌈3(h−1)/2⌉ + 1 and ⌈x⌉ = −⌊−x⌋.)
- **Calibration beyond the bijection range.** The census above tests the first-passage law for τ between J and 20J,
  where nothing is proved beyond Slitni's density-zero range (1.95 J). It holds to Poisson accuracy on 3·2^20 seeds.
  It supports the heuristic on average over seeds, which is not the question for one seed.

## 4. Do our tools say anything there?

### 4.1 `./p affine` as shipped: inert, for a reason

**Computed** (`affine/H_desc.toml`, `H_merge.toml`, `H_relay.toml`; map given as an explicit branch table
(3n)/2, (3n−1)/2): 0 leaves, 1024 open nodes at depth 10 in each grammar, tiling verified by the tool.

**Obstruction (paper + the run above).** Grammar excluded: every certificate built from descent (a forced image
below the start) or from contacts H^i(x) = H^j(y) between two seeds. That is what our forests, our helpers (cheaper
starts used as induction hypotheses) and our price induction (a well-founded ranking of starts) are made of. H is
strictly increasing with slope 3/2 on both branches and injective on ℤ and on ℤ₂, so a contact forces one seed to lie
on the other's orbit, and no image of a positive seed descends.
Not excluded: certificates that carry the counter (4.2), which certify halting classes only; non-contact relations
between seeds, such as the difference law δ_t = round(2δ_{t+1}/3) (Slitni Prop. 15.7); anything arithmetic about K.

### 4.2 A counter forest (my extension, `counter_forest.py`; not in `principia/affine`)

Nodes are classes mod 2^d with the counter; a leaf is a class that halts at depth d. Exact tiling at every depth.

| depth d | 3x+1, descent grammar (`./p affine`) | 5x+1, descent grammar | Antihydra, counter forest |
|---|---|---|---|
| 8 | 0.0742 | 0.2734 | 0.4141 |
| 12 | 0.0552 | 0.2461 | 0.4023 |
| 18 | 0.0286 | 0.2283 | 0.3915 |
| 22 | — | — | 0.3869 |
| limit | 0 (Terras) | positive | 1 − r = 0.381966 |

(Open share = R_d / 2^d, with R_d the number of residue classes mod 2^d still open at depth d. Antihydra leaves appear only at depths ≡ 1 mod 3.) **Reading:** the Antihydra forest behaves like
the 5x+1 descent forest, not like the 3x+1 one: a positive share stays open at every depth. The seed 8 is open at
every depth if the machine does not halt, so it is a thread point in the sense of CONTROLS row 9, and no finite forest
says anything about it. This is Slitni's Cor. 15.2 in our format; it adds no information.

### 4.3 Parity-vector statistics, density, cycles

- Statistics: section 3. Fair-coin behaviour to 2^23 terms on every test I ran; the community has the counter to 2^38.
- Density: the family statements are Slitni's (Cor. 15.2, Thm 15.9); our census extends the evidence, not the proof.
- Cycles (CONTROLS row 3 analogue, Computed): a periodic parity word of length J gives the 2-adic point
  P/(3^J − 2^J) ∈ [0,1], with P = Σ p_i 2^i 3^(J−1−i). The denominator is never small, so 0 and 1 are the only integer
  periodic points. In the "world q" of seeds p/q (map p → 3p/2 or (3p − q)/2) there are cycles, e.g. 2/5 ↔ 3/5, which
  never halts. As in Collatz, what singles out the integers is integrality, not size.

### 4.4 Cheap tests for any claimed Antihydra proof (the CONTROLS idea, transferred)

| # | Control | What it catches | Witness |
|---|---|---|---|
| A1 | Neighbour seeds | a non-halting argument that never uses the seed | τ(16) = 22; seeds 6, 10, 14, 20, 22, 24, 30, 36, 38 halt (Computed) |
| A2 | 2-adic neighbours of 8 | arguments using finitely many binary digits | halting seeds ≡ 8 mod 2^J for J = 4..20, e.g. 24, 232, 7048, 46856, 4472840, 415236104 (Computed); in general Slitni Lemma 15.20, Thm 15.24 |
| A3 | Explicit halting class | "large counter relative to size is safe" | counter a and 2^(a+1) ∣ h − 1 halts in exactly a+1 rules (Slitni Lemma 15.23; Computed a < 12) |
| A4 | Rounding-choice foils | arguments blind to floor vs ceiling at odd steps | gotrevor notes 33, 35 (Lean): halting members are dense around Antihydra |
| A5 | Size-only potentials | V(h) = c log h + o(log h) | seed 2^m + 1 (Slitni Remark 15.30d) |
| A6 | Reflection | sign-blind arguments must decide Hydra and Antihydra together (forbids nothing by itself; say so) | H(1−h) = 1 − H(h) |
| A7 | Hidden invariants | a naive residue model | the fn. 23 machine: predicted to halt, proved not to (3 ∣ n) |
| A8 | Effectivity | "frequency tends to 1/2" presented as non-halting | Π⁰₁ needs a threshold below the simulated range (2^38 rule steps) |
| A9 | Test-statistic calibration | nominal χ² on residues of consecutive terms | surrogate sd 1.5–2.1, not 1 (`surrogate_mod.py`) |

## 5. Do their arguments transfer back to Collatz?

| Their argument or object | Collatz counterpart | Verdict |
|---|---|---|
| Gambler's ruin, "probviously" | Terras/Everett parity bijection, the Lagarias–Weiss walk | Same mechanism, already ours. Exact for Haar measure in both. In 3x+1 the drift is negative, so the open set is null and the claim is "no integer in a null set"; in Antihydra it is "one integer in a set of measure 0.38". Different type of statement. |
| "Bad models predict halting w.p. 1" (fn. 23) | CONTROLS rows 14, 27 (invariant labels 1[d ∣ n] in 3x+d); Rawat's stationary-frequency correction | Same lesson, independently learned. Worth citing as an outside example. |
| Closed tape languages, the BB(5) deciders (regular, weighted) | matrix / arctic interpretations for the Yolcu–Aaronson–Heule systems | Cousins. Barriers on both sides: Slitni Thms 15.21–15.26 there; Nashida, Pirinen, rStation 40/60/86 (Wren) here (library, abstract level). |
| Foils (gotrevor) | world transfer, planted maps (CONTROLS rows 1, 4, 23, 37) | Same method under another name. ROSETTA row added. |
| H^s(2^s t + 1) = 3^s t + 1, explicit halting class | Conway's mountain T^j(2^k m − 1) = 3^j 2^(k−j) m − 1, thread point −1 (n-c612dca992 §2a) | Same: the odd-branch fixed point (1 for H, −1 for T) attracts 2-adically. |
| Twisted Syracuse map w → 3^(v−1)(3w+1)/2^v, v = v₂(3w+1) (Slitni Prop. 15.3) | Syracuse map w → (3w+1)/2^v | Thresholds on the running mean of v: Hydra 3/2, a divergent 3x+1 orbit log₂3 = 1.585, Antihydra 3. Slitni's remark; a clean way to place the three problems on one axis. |
| Mahler-type tools (Dubickas, Flatto–Lagarias–Pollington) | divergence half | Dubickas Thm 5 already gives complexity > 1.7095 m for the parity word of a divergent 3x+1 orbit (library `oa-w2155340088`); rStation 168 runs Mahler's reduction for Collatz. Non-automaticity (Slitni Thm 15.16) does **not** transfer (his Remark 15.19: the Collatz parity word enters through partial sums, not a power series at a fixed point). |
| Orbits never merge | merging is the whole basis of our pair steps P(b) ↔ P(9b−1) | No transfer in either direction (4.1). This is the main structural difference. |

Reverse direction (ours → theirs): the controls list 4.4, the census, the reflection. Small.

## 6. The "funny computer science problem with 0s and 1s", and its neighbours

Best match for the user's half-memory: **Yolcu–Aaronson–Heule**, covered by Quanta in August 2020 ("a rewriting system
with seven symbols and 11 rules"). Second candidates, if "machines" was the point: the October–November 2026 wiki
entries that compile Collatz statements into small Turing machines (below).

| Item | Reduces Collatz (or a relative) to | What was actually proved | Connection to our tools / ledger |
|---|---|---|---|
| Yolcu, Aaronson, Heule, "An automated approach to the Collatz conjecture", CADE 2021; J. Autom. Reason. 2023; arXiv:2105.14697 | termination of a string rewriting system on mixed binary–ternary digit strings (11 rules) | the equivalence; SAT-found natural/arctic matrix interpretations prove termination of every subsystem of T with one rule removed, and weakenings (Thms 4.9, 4.10: a non-convergent orbit cannot avoid any class mod 4, nor the classes 2, 3, 4, 6 mod 8); classes 1, 5, 7 mod 8 open (USD 500 each). Collatz itself: not proved. (Statements as in our library summary `yolcu2021`; proofs not read by me.) | already used: n-d875a46d6d (our Meet(B, 4B−1) as joinability in their system), n-cf425f0e2c, n-c612dca992 §2d, n-f398b9d695; library `yolcu2021`. Their residue-avoidance statements are in the language of our forests. |
| bbchallenge, BB(5), arXiv:2509.12337 (Coq-BB5) | (not Collatz) halting of all 181,385,789 enumerated 5-state machines | S(5) = 47,176,870, Σ(5) = 4,098, in Coq; 13 sporadic machines by hand proofs; "no 5-state Cryptids" | the finite-split analogy in n-c612dca992 §1; deciders = regular invariants (section 5) |
| Conway 1972, "Unpredictable iterations"; FRACTRAN | halting of Minsky machines to reachability of 1 under generalized Collatz maps | undecidability for the class | n-c612dca992 §2: says nothing about the single map 3x+1 |
| Kurtz–Simon 2007 | "does g reach 1 from every start" for generalized Collatz maps | Π⁰₂-complete | same note; matches the Π⁰₂ shape of Collatz (section 7) |
| De Mol 2008 (2-tag system with 3 rules); Stérin–Woods 2020 (base conversion, quasi-cellular automaton) | Collatz iteration as a tag system / as a base-3 to base-2 conversion on a grid | simulations and structure; no convergence statement | bradley n-f74ff59495, n-c1bd8e8629 |
| 2026, rewriting barriers: Nashida (Zenodo), Pirinen (Zenodo), Wren (rStation 40, 60, 86) | — | natural / arctic / nonnegative-real matrix interpretations make no progress on the open YAH systems; normal 2-adic witnesses in the open classes | library, abstract level only; the Collatz-side twin of Slitni's "no regular certificate" |
| 2026, machines: Weak Collatz BB(14) (Reams, Lean, verified by Ligocki); Collatz BBB(17) (Mira-Cult; Lean by G. Morse); 5n+1 BB(9) and Conway amusical BB(8) (Knight); 5n+3 Post tag system (sheep, Ligocki) | Collatz statements as halting / quasihalting of explicit small machines | the compilations (some Lean-checked per the wiki); the conjectures stay open | section 7; "5n+1 from 7" is CONTROLS row 5's world as a single-orbit cryptid |
| Dos Santos et al., arXiv:2610.22603 | BB(6) holdouts to Collatz-like systems | Lean-verified accelerations for eleven machines; halting open | a source of new Collatz-like maps to use as worlds |
| guilhermeferreiradasilva n-90ad49065a (Principia, 22 Dec 2026) | the Farkas family F_a (F_3 is the provable variant used by Yolcu–Aaronson–Heule); a rewriting system for F_7 | computations, per the note (not reviewed here) | in-project use of the same reduction |

Not verified beyond a search snippet: Brauer, arXiv:2506.21728 (a base-10 finite automaton for the Collatz function).

## 7. Logical strength (breadcrumb)

- Antihydra halting is Σ⁰₁; non-halting is Π⁰₁. A proof of non-halting from an asymptotic statement needs effectivity.
- **Cycle half** of Collatz (`NoNontrivialCycle`) is Π⁰₁: a cycle is a finite witness. That is the level of ordinary
  Busy Beaver cryptids, and the wiki's "Weak Collatz" BB(14) machine sits there (Reading: the wiki does not define
  "weak"; I take the usual meaning, no nontrivial cycle, as the one a halting machine can test).
- **Full Collatz** and the divergence half are Π⁰₂. The wiki handles such statements with beeping busy beavers
  ("finite beeping is Σ₂-complete"); the Collatz BBB(17) machine sits there. Kurtz–Simon's class is Π⁰₂-complete.
- So in BB terms our `open_steps_iff` splits into one halting-type half and one beeping-type half. Antihydra is of the
  first type but resembles the second in difficulty, because its Π⁰₁ statement is about statistics of one orbit.

## 8. Verdict, both ways

- No argument we know, ours or theirs, proves that Antihydra halts, and none proves that it does not. The evidence
  (2^38 rule steps by the community; 2^23 terms and a 3·2^20-seed census here) is consistent with the fair-coin model.
- Our forest and helper machinery does not apply to H (Obstruction 4.1), and nothing from the Antihydra literature
  closes or shortens any step of our Collatz chain. What transfers is vocabulary, controls and two outside examples.
- I am not posting a Principia note: the survivors (reflection, census, controls list) are small and mostly a map of
  other people's work. If the coordinator wants an explainer, sections 0, 2.1, 4.4 and 5 are the material.

**Next steps someone could pick up.**
1. Write real summaries for the three stub library entries that quote Antihydra (Rawat, Duda, Dos Santos beyond the
   abstract) and add mfornet's and gotrevor's repos to the watch list; Slitni's open questions (1)–(7) are a ready menu.
2. A Collatz-side test of Slitni's collision bound: his Prop. 15.7(d) bounds pairs with h_J(n) ≡ h_J(n′) mod 2^L by a
   base-3/2 digit count. The analogue for T (pairs of starts with T^J(n) ≡ T^J(n′) mod 2^L) is the object behind our
   pair-coalescence rows in ROSETTA; checking whether his round(2x/3) backward-difference trick has a T version is a
   bounded, exact-integer question.

## 9. Sources

- https://wiki.bbchallenge.org/wiki/Antihydra , /wiki/Hydra , /wiki/Hydra_function , /wiki/Cryptid ,
  /wiki/Generalized_Collatz_Problem , /wiki/1RB0LE_1LC1RA_---1LD_0RB1LF_1RD1LA_0LA0RD
- https://www.sligocki.com/2024/07/06/bb-6-2-is-hard.html
- arXiv:2509.12337; arXiv:2105.14697; arXiv:2610.22603; arXiv:2007.06979
- https://www.scottaaronson.com/papers/bb.pdf
- doi:10.5281/zenodo.24537682 (Slitni); doi:10.1017/S0017089508004655 (Dubickas)
- https://github.com/mfornet/antihydra-autoresearch ; https://github.com/gotrevor/collatz-cryptid ;
  https://github.com/google-deepmind/formal-conjectures (BeaverMathOlympiad.lean)
- https://www.quantamagazine.org/computer-scientists-attempt-to-corner-the-collatz-conjecture-20200826/
- Project notes: n-c612dca992, n-d875a46d6d, n-cf425f0e2c, n-f398b9d695, n-f74ff59495, n-c1bd8e8629, n-90ad49065a
