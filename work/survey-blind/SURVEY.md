# The Collatz (3x+1) Problem in Late 2026: A Survey of Approaches, Barriers, Formalization, and the AI Wave

The Collatz conjecture remains open as of December 2026. Nothing proved since Tao's 2019 theorem has crossed the gap from "almost all" to "all". The 2024–2026 activity, much of it AI-assisted and Lean-checked, has added real but incremental results: natural-density and explicit-clock versions of Tao's theorem, more excluded cycle lengths, and larger verification ranges. It has also produced one high-profile false "disproof" that exploited a proof-checker bug.\[1\]

**Source-status legend used throughout:** [PR] = peer-reviewed; [PP] = preprint (arXiv, Zenodo, or another preprint server, not yet refereed); [INF] = informal (blog, GitHub, news, encyclopedia); [AI] = AI-assisted or AI-generated, by the authors' own disclosure. Tags can combine (e.g., [PP][AI]).

## TL;DR

- **Status:** The conjecture is open. The best unconditional theory is still Tao's "almost all orbits attain almost bounded values" (arXiv 1909.03562; Forum Math. Pi 10 (2022) e12) [PR].\[2\] Computation has verified convergence below 2^71 (Bařina, J. Supercomput. 81:810, 2025) [PR], and the verification site reports ≈2^71.02 [INF]. The only refereed cycle bound is Hercher's "no m-cycles with m ≤ 91" (J. Integer Seq. 26 (2023), Art. 23.3.5, with a 2026 corrigendum) [PR].\[3\] Unrefereed, AI-assisted Lean artifacts claim m ≤ 101 and m ≤ 111 [INF][AI].
- **Barriers:** Whole method classes provably cannot finish the job. Arguments using only finitely many residues mod 2^k fail because the 2-adic integer −1 is a non-descending fixed point. Purely statistical arguments cannot tell 3x+1 apart from 3x−1, which has three positive cycles. Uniform methods for generalized Collatz maps are ruled out by Conway (1972) and Kurtz–Simon (2007, Π⁰₂-completeness). Natural matrix interpretations provably fail on the unary rewriting encoding (Yolcu–Aaronson–Heule, J. Autom. Reasoning 2023) [PR]. Any proof must exploit the joint 2-adic/Archimedean arithmetic of the specific pair (2,3).
- **AI in 2024–2026:** No AI system has proved or disproved Collatz. The one "formal disproof" (Ramana Kumar's CollatzLean, 25 July 2026) exploited a Lean kernel soundness bug, Lean issue #14576 [INF][AI].\[4\]\[5\] Genuine AI-assisted contributions are incremental and mostly unrefereed:
  - Mazur's natural-density, logarithmic-time strengthening of Tao, plus a claimed Lean formalization of Tao's theorem [PP][AI];
  - m-cycle exclusions up to 100–111 [INF][AI];
  - claimed improvements of the Krasikov–Lagarias x^0.84 predecessor exponent to x^0.90 [PP][AI].
  None of these comes with independent expert refereeing yet.

## Key Findings

1. **The real frontier is the "distributional-to-pointwise" step.** Everything proved for infinitely many n holds for "almost all" n, in a density sense. Upgrading to "all n" needs a rigidity statement about individual orbits, and no current tool supplies one.
2. **Cycle exclusion is a computation-limited Diophantine game.** Each increment in m, the number of local minima, needs either an exponentially larger verification bound or a cleverer local argument. The method cannot reach "no cycles at all" on its own.
3. **Verification below 2^71 is large but logically weak.** A heuristic counterexample, if one exists, is expected to be astronomically large. The result's main mathematical use is as an input to cycle bounds.
4. **The best-documented 2025–2026 advances** are:
   - Gonçalves–Greenfeld–Madrid's extension of Tao to generalized maps (Indiana Univ. Math. J. 74 (2025) 1–46) [PR];
   - Inselmann's natural-density trajectory results (arXiv 2402.03276) [PP];
   - Mazur's natural-density/log-time theorem (2026) [PP][AI];
   - Bařina's 2^71 verification [PR].
5. **Formal verification has moved fast in 2026.** Terras's density theorem, Korec's theorem, Hercher's m ≤ 91, and conditional cycle bounds up to m ≤ 111 have Lean 4 formalizations. Most are hobbyist or AI-assisted GitHub artifacts, not refereed publications. Bařina's computation is assumed as a hypothesis, not formally verified.
6. **The automated-reasoning line has produced only weakenings.** The rewriting/SAT/matrix-interpretation approach (Yolcu–Aaronson–Heule) proves weakenings of Collatz and one important impossibility result. There is no evidence it scales to Collatz itself.

---

## 1. Taxonomy of Approaches

| Approach | Key idea | Best result (status) | Limitation | Key references |
|---|---|---|---|---|
| Stopping time / density | Parity vectors of length k ↔ residues mod 2^k; most residues contract | Tao: for any f→∞, Col_min(N) < f(N) for almost all N in logarithmic density [PR]. Natural density with a log-time clock claimed by Mazur 2026 [PP][AI] | Always leaves a density-zero exceptional set | Terras 1976; Everett 1977; Allouche 1979; Korec 1994; Tao 2022; Inselmann 2024; Mazur 2026 |
| Cycle exclusion | Cycle equation 2^K·n = 3^m·n + (sum), Baker/Rhin bounds on \|K log 2 − m log 3\|, plus computational lower bound on cycle minimum | No m-cycles with m ≤ 91 [PR]; claimed m ≤ 95/100/101/111 [PP/INF][AI]; ≥1.375·10^11 odd terms in any nontrivial cycle [PR] | Excluded m grows only logarithmically with the verification bound | Steiner 1977; Eliahou 1993; Simons–de Weger 2005; Hercher 2023 |
| 2-adic / ergodic | T extends to Z_2, is measure-preserving and ergodic, and is conjugate to the shift via Φ | Rational cycles ↔ periodic parity vectors; Φ structure (Bernstein–Lagarias 1996) [PR] | Over Z_2 every parity behavior occurs; integrality and positivity are invisible | Lagarias 1985, 1990; Bernstein 1994; Bernstein–Lagarias 1996; Siegel 2024 |
| Inverse tree / predecessor density | Count π_a(x) = #{n ≤ x : orbit of n hits a} | π_a(x) ≥ x^0.84 (Krasikov–Lagarias 2003) [PR];\[6\] x^0.90 claimed (Mazur 2026) [PP][AI] | Exponent 1 would still not give "all" | Applegate–Lagarias 1995; Krasikov–Lagarias 2003; Wirsching 1998 |
| Probabilistic models | Random walk with drift log(3/4) per odd–even pair; branching processes | Predicts total stopping time ~ (2/log(4/3))·log n; no divergence for 3x+1, divergence for 5x+1 | Heuristic only; blind to exceptional orbits | Lagarias–Weiss 1992; Kontorovich–Lagarias 2009/2010 |
| Computational verification | Sieve residue classes mod 2^k that provably descend, GPU-accelerate the rest | All n < 2^71 converge [PR]; ≈2^71.02 [INF] | Finite; useful mainly as input to cycle bounds | Oliveira e Silva 2010; Bařina 2021, 2025 |
| Generalizations | qx+1, 3x+d, Hasse/Matthews maps, Conway maps, number rings, F_2[x], Mahler 3/2 | Conway undecidability; Kurtz–Simon Π⁰₂-completeness [PR];\[7\]\[8\] Tao-type results for generalized maps [PR] | Shows what is not provable uniformly | Conway 1972; Kurtz–Simon 2007; Gonçalves–Greenfeld–Madrid 2025; Flatto–Lagarias–Pollington 1995 |
| Rewriting / SAT / termination | Encode Collatz as a string rewriting system; search for matrix/arctic interpretations with SAT | Equivalence to termination; automated proofs of weakenings; impossibility for natural matrices on the unary encoding [PR] | No interpretation found for the full system; none may exist | Zantema 2005; Yolcu–Aaronson–Heule 2021/2023 |
| Analytic / spectral (minority) | Encode periodic points via a (p,q)-adic "numen" function and a Wiener-Tauberian theorem\[9\] | Reformulations; no new 3x+1 theorems [PP] | Unproven usefulness | Siegel 2022/2024 (arXiv 2412.02902) |
| Machine learning | Train transformers to predict long Collatz steps | Up to 99.7% accuracy in some bases [PP] | Studies learnability, not the conjecture | Charton–Narayanan, arXiv 2511.10811 |

---

## 2. The Main Lines of Attack

### 2.1 Stopping-time and density results

**Foundations (Terras, Everett).** For the accelerated map T(n) = n/2 (n even), (3n+1)/2 (n odd), Terras proved two things (Acta Arith. 30 (1976) 241–252; 35 (1979) 101–102) [PR]:
- The first k parity bits of n are exactly determined by n mod 2^k, and every parity vector of length k occurs exactly once mod 2^k.
- Consequently T^k(2^k·q + r) = 3^{j}·q + T^k(r), where j is the number of odd steps.

When 3^j < 2^k, the class contracts for all large q. A binomial counting argument then shows that the set of n with finite stopping time (some iterate below n) has natural density 1. The exceptional density after k steps is at most 2^{−ηk}, with η = 1 − H(1/log₂3) ≈ 0.05004 (as summarized by MathWorld [INF], following Lagarias 1985 [PR]).\[10\] Everett proved the density-one statement independently (Adv. Math. 25 (1977) 42–45) [PR].

**Sharper descent.** Allouche (1979) showed descent below n^θ for θ > 0.869 [PR].\[11\] Korec (Math. Slovaca 44 (1994) 85–89) [PR] extended this to every θ > log 3/log 4 ≈ 0.7925.\[12\]\[13\]

**Tao (2019/2022).** Tao proved that for any f(N)→∞, Col_min(N) < f(N) for all N outside a set of logarithmic density zero (arXiv 1909.03562; Forum Math. Pi 10 (2022) e12) [PR].\[14\] The key new ingredients were:
- a first-passage analysis for the odd-to-odd Syracuse map;
- the observation that the Syracuse random variables have approximately self-similar 3-adic distributions;
- a Fourier-decay estimate for those distributions modulo 3^n, controlled by a renewal-process argument.

Tao explains why he works in logarithmic rather than natural density: his approximations carry a multiplicative uncertainty of size exp(O(√n)). He also identifies fine-scale mixing of the whole random affine map as a missing input for a natural-density result. This account of his Remarks 1.4, 1.16 and 7.5 comes from Mazur 2026 [PP].\[13\] In the slides for his 2020 public talk "The Notorious Collatz conjecture" (posted on terrytao.wordpress.com), Tao says the result "is about as close as one can get to the Collatz conjecture without actually solving it." He adds that "the statistical methods used in the proof seem to be unable to fully resolve the conjecture" [INF].

**Follow-ups since 2022:**
- **Gonçalves, Greenfeld, Madrid,** "Generalized Collatz maps with almost bounded orbits," Indiana Univ. Math. J. 74 (2025) 1–46 (arXiv 2111.06170) [PR].\[15\]\[16\] They extend Tao to maps that divide by p when possible and otherwise apply x ↦ qx + r, under conditions on (p,q). The hypotheses of their Theorem 1.3 are exact: p and q coprime, q < p^{p/(p−1)} (the regime where the random model contracts), and qj + r(j) ≡ 0 (mod p); the authors write that q < p^{p/(p−1)} is "the most crucial condition." The authors could not find maps with all orbits apparently bounded once q ≥ p^{p/(p−1)}. They also note explicitly that Conway's undecidability forces any proof of Collatz to use special properties of the map.
- **Inselmann,** arXiv 2402.03276 (v3, Aug 2024) [PP]. In natural density, Inselmann gives two-sided trajectory control of the shape (√3/2)^k·m^{1±ε} up to the maximal logarithmic horizon.\[17\]\[18\] This yields descent below every fixed power n^ε for natural-density-almost-all n.\[13\] That improves Korec, and it improves Tao's result for power-type thresholds by replacing logarithmic with natural density.\[18\] Inselmann himself remarks that the method seems unlikely to handle arbitrary slowly growing thresholds.\[13\]
- **Mazur,** "Natural-density almost-bounded Collatz orbits in logarithmic time," v2, July 21, 2026 (proofatlas.ai) [PP][AI]. Mazur claims that for every f→∞ a natural-density-one set of N has Col^m(N) < f(N) with m ≤ C·log N, where C = 1509503/(5000 log 2) < 436. A Syracuse clock of < 145 is also given.\[13\]
  - The proof compares natural and logarithmic first-passage laws using Rhin's irrationality measure for log₂3.\[13\]
  - The "claim chain, constants, time conversion, and lower bracket have been checked in Lean 4."\[13\]
  - Mazur states that generative AI (OpenAI Codex, Claude Code; models "GPT-5.5 and Fable 5") "played a substantial role."\[13\]
  - **Assessment:** this is the most significant claimed post-Tao theorem. It answers the natural-density question that Tao called plausible and that Gonçalves–Greenfeld–Madrid (§1.3) described as "a very hard task and still … out of reach"; they proved natural-density descent only for power thresholds N^(γ+c), with γ = ((p−1)/p)·log_p q (their Theorem 1.8). It is unrefereed, so treat it as a strong but unconfirmed claim. The Lean check reduces but does not remove the risk of mis-stated theorems.
- **A cluster of late-2026 preprints** builds on Mazur and Inselmann: coalescence of orbits and natural density of invariant sets (arXiv 2611.39424); polylogarithmic descent in natural density (Hexagon 2610.00299); stretched-logarithmic descent (aixiv) [PP, several AI-assisted].\[12\]\[19\]\[20\] Lau (Hexagon 2610.00249) and Banthia (Palomar Registry, 11 Dec 2026) claim an explicit positive natural density of integers that provably reach 1 within ⌊10.46 ln n⌋ steps, with density constant 1/D, D = 2^(2^(2^156)) [PP][AI]. MathWorld reports the Banthia proof as "AI-assisted" and "verified in Lean" [INF].\[10\] Such explicit positive-density statements are consistent with Tao's fixed-target estimate combined with the 2^71 verification. Their novelty is explicitness and the use of natural density, not a new mechanism.

### 2.2 Cycle results

**The cycle equation.** A cycle with K total halvings and m' odd steps satisfies n·(2^K − 3^{m'}) = Σ 3^{m'−1−i}·2^{k_i}, the Böhm–Sontacchi criterion. Any cycle therefore needs 2^K close to 3^{m'}, which forces K/m' to be a good rational approximation to log₂3. Baker-type lower bounds on |K log 2 − m' log 3| (Rhin's bound is the one used in practice) combine with a lower bound on the cycle's minimum, coming from computational verification, to force cycles to be long.\[21\]

**History of bounds:**
- **Steiner (1977)** [PR] ruled out "1-cycles": cycles with a single increasing run followed by a single decreasing run.\[21\]
- **Simons (2005) and Simons–de Weger,** "Theoretical and computational bounds for m-cycles of the 3n+1 problem," Acta Arith. 117 (2005) 51–70 [PR]. They introduced m-cycles, meaning cycles with m local minima (m blocks of odd steps followed by even steps). Using then-current verification bounds they excluded m ≤ 68.\[22\]
- **Eliahou,** Discrete Math. 118 (1993) 45–56 [PR].\[23\] Eliahou gave lower bounds on total cycle length tied to continued-fraction convergents of log₂3. Lagarias (1985) [PR] had earlier shown that nontrivial cycles have length > 275,000, per MathWorld [INF].\[10\]
- **Hercher,** "There are no Collatz m-cycles with m ≤ 91," J. Integer Seq. 26 (2023), Art. 23.3.5; arXiv 2201.00406 [PR]. Hercher bootstraps lower bounds on K, the number of odd terms, until they exceed the Simons–de Weger upper bound K < 1.4784·m·δ^m < 2.2·10^20 for m ≤ 91.\[23\]\[24\] If the conjecture is verified up to 3·2^69, which Bařina's 2^71 covers, every nontrivial cycle has at least 1.375·10^11 odd terms.\[25\] He also notes that the earlier Hercher–Puchert bound was K > 7.2·10^10.\[23\]
  - **Corrigendum (JIS, June 2026)** [PR]: the derivation of one inequality in the proof of Theorem 21 "contains an error." It is repaired by a convexity argument, and the theorem stands. Hercher credits Xinjun Wang for pointing out the mistake.\[3\]

**2026 claims beyond 91.** None is peer-reviewed, and most are AI-assisted:

| Claim | Author / venue | Status | Notes |
|---|---|---|---|
| m ≤ 95 | Xinjun Wang, Zenodo 10.5281/zenodo.21017296 (29 Jun 2026) | [PP] | Uses 2^71, two Simons–de Weger odd-step bounds, and finite certificates for 92–95.\[10\]\[26\] Sadeghi et al. criticized an earlier version for using denominator 91 instead of m; MathWorld says the updated manuscript uses the actual m.\[10\]\[27\] An earlier m ≤ 94 deposit exists\[28\] |
| m ≤ 91 (Lean) | H. Sadeghi, Palomar Registry (15 Nov 2026) | [INF] | Lean proof conditional on Bařina's 2^71; MathWorld says the registry "checked this conditional theorem"\[10\] |
| m ≤ 100 (Lean) | Sadeghi, Ma, Pasumarthi, Hexagon 2612.00599v2 (6 Dec 2026) | [PP][AI] | About 10,000 lines of Lean 4; cases 92–100 use compiled evaluation, not pure kernel checking; "AI assistance with proof mechanization." Author lists differ across indexes\[10\]\[27\] |
| m ≤ 101 (Lean) | Justin Alick, GitHub collatz-m-cycles-101-lean | [INF][AI] | Kernel-checked, assuming 2^71 verification and Rhin's bound; axiom audit shows only standard axioms; developed with Claude Code\[10\]\[29\] |
| m ≤ 111 (Lean); m ≤ 127 computed | Lee Marshall, GitHub (v1.0, Oct 2026) | [INF][AI] | "Three-rise" method; README: "Generated by AI (Claude, Anthropic) under Lee Marshall's direction"; extension beyond 111 not formally verified\[30\]\[31\] |
| m ≤ 126; m ≤ 130 | A. R. Ali (Gemini-assisted); B. Daley (C programs) | [INF] | Computed; headline theorems not in Lean\[21\]\[32\] |

**Interpretation.** These artifacts look methodologically plausible: they refine the local analysis of consecutive increasing runs instead of relying only on larger computation. Several are kernel-checked modulo clearly stated hypotheses. A responsible summary is that m ≤ 91 is established, m ≤ 101 to 111 is likely correct but unrefereed, and beyond that is unaudited computation. Even m ≤ 10^6 would say nothing about cycles with more local minima, or about divergent orbits.\[29\]

### 2.3 2-adic and ergodic approaches

- **Extension to Z_2.** T extends continuously to the 2-adic integers. There it preserves Haar measure, is ergodic, and is strongly mixing (Lagarias 1985, Amer. Math. Monthly 92, 3–23 [PR]).
- **Conjugacy to the shift.** The map Q∞, sending x to its parity vector, is a homeomorphism of Z_2. Its inverse Φ conjugates the 2-adic shift S to T: Φ∘S∘Φ^{−1} = T (Bernstein, Proc. AMS 121 (1994) 405–408 [PR]; Bernstein–Lagarias, Canad. J. Math. 48 (1996) 1154–1169 [PR]).\[33\]\[34\] Φ is "solenoidal": it respects congruences mod 2^n.\[35\] The induced permutation mod 2^n has order 2^{n−4} for n ≥ 6.\[33\] Monks–Yazinski (Discrete Math. 275 (2004)) [PR] found an autoconjugacy.
- **Rational cycles.** Eventually periodic parity vectors correspond exactly to rational 2-adic integers. Lagarias, "The set of rational cycles for the 3x+1 problem," Acta Arith. 56 (1990) 33–53 [PR], studies cycles of T on rationals with odd denominator. Equivalently, these are cycles of the 3x+d maps. Integer cycles of 3x+1 are the rational cycles with denominator 1.
- **Lagarias's Periodicity Conjecture.** Q∞ should map rationals with odd denominator to eventually periodic sequences. This is equivalent to the absence of divergent rational trajectories, and it remains open.
- **What the 2-adic picture buys.** It is the organizing language for Terras, for cycle equations, and for Tao's 3-adic distributions. **Why it cannot finish the problem:** over Z_2, T is conjugate to a full shift, so every parity behavior occurs. This includes the fixed point −1, since T(−1) = −1, and divergent-looking orbits. The conjecture is a statement about which 2-adic points are positive rational integers, and the 2-adic dynamics cannot detect that.

### 2.4 Inverse-tree and predecessor-density approaches

The Collatz graph (edges n → T(n)) is conjectured to be a tree rooted at the cycle {1,2}. Inverse iteration gives n ← 2n always, and n ← (2n−1)/3 when n ≡ 2 mod 3. Lines of work:
- **Applegate–Lagarias,** Math. Comp. 64 (1995) 411–426 and 427–438 [PR]. Tree-search and Krasikov-inequality density bounds; Krasikov's 1989 difference inequalities (mod 3^k) yield linear programs.\[10\]\[36\]
- **Krasikov–Lagarias,** "Bounds for the 3x+1 problem using difference inequalities," Acta Arith. 109 (2003) 237–258; arXiv math/0205002 [PR].\[37\]\[38\] For any a ≢ 0 mod 3 and x large enough, π_a(x) ≥ x^0.84.\[39\]\[40\] This is still the refereed record.\[36\]
- **Wirsching,** The Dynamical System Generated by the 3n+1 Function (Springer LNM 1681, 1998) [PR]. A functional-equation and predecessor-density program.
- **2026 unrefereed claims.** Mazur, "Certified x^0.90 lower bounds for Collatz predecessor sets," July 2026 [PP][AI], claims π_a(x) ≥ C_a·x^{901/1000}. It uses a level-18 LP certificate with 344,373,768 inequalities "checked with exact integer arithmetic," and is formalized in Lean except for two native-computation steps replayed in Python and C++.\[41\] Other GitHub claims:
  - msharpe248, x^0.8676 in Lean, x^0.895 informally;\[42\]
  - Daley, x^0.9295, not in Lean;\[21\]
  - dpalmqvist, 0.9251.\[21\]
  These are all [INF], several AI-assisted. Audits were pending as of late November 2026.\[43\]

**Limitation.** Pushing the exponent toward 1 is a genuine quantitative improvement. Still, even π_1(x) ≥ x/(log x)^C would not exclude a single divergent orbit or a second cycle.\[21\] The tree approach also inherits the 2-adic blindness: the backward tree from a hypothetical second cycle has the same local statistics.

### 2.5 Probabilistic and heuristic models

- **Basic drift.** Each odd step multiplies by roughly 3/2 and each even step by 1/2. With parity bits modeled as independent fair coins, log T^k(n) performs a random walk with mean drift (1/2)·log(3/4) < 0 per step. Equivalently, the geometric-mean factor is √3/2 per step.
- **Predictions.** The model predicts that orbits decrease. Total stopping time is asymptotically about (2/log(4/3))·log n ≈ 6.95·log n in T-steps. Maximum excursions are polynomial in n.
- **Lagarias–Weiss** (Ann. Appl. Probab. 2 (1992) 229–261) [PR] and **Kontorovich–Lagarias**, "Stochastic models for the 3x+1 and 5x+1 problems" (arXiv 0910.1944; in The Ultimate Challenge, AMS 2010) [PR].\[44\] These develop branching-random-walk models that predict stopping-time extremes, with good agreement with data.
- **qx+1.** For q = 5 the factor is √5/2 > 1. The models predict that almost all orbits diverge, while finitely many cycles exist (e.g., through 13 and 17). Terras's argument transfers essentially verbatim with 3 replaced by q (Siegel 2024 notes this) [PP].\[45\]

**Status.** These are heuristics, not proofs. Their verified predictions (stopping-time distributions, path records) are strong evidence that the conjecture is true. By construction they cannot rule out a measure-zero exception.

### 2.6 Computational verification

- **Records.** Oliveira e Silva verified 19·2^58 ≈ 5.48·10^18 (2008; Math. Comp. 68 (1999) for path records; chapter in The Ultimate Challenge 2010) [PR]. Bařina, "Convergence verification of the Collatz problem," J. Supercomput. 77 (2021) 2681–2688, reached 2^68 [PR].\[10\] Bařina, "Improved verification limit for the convergence of the Collatz conjecture," J. Supercomput. 81, Art. 810 (2025), reached 2^71 ≈ 2.36·10^21 [PR].\[46\]\[47\] The project log records 2^70 on 2023-07-09 and 2^71 on 2025-01-15. The live site reports 2075·2^60 ≈ 2^71.02 with work units of 2^40 [INF].\[48\]
- **Methods.**
  - Large 2^k sieves discard residue classes that provably descend within k steps.
  - Precomputed tables of 3^j allow jumping k steps at once.
  - Only "convergence below n" is tested, not the full path to 1, since inductively that suffices.
  - The code is CPU/GPU optimized; Bařina reports a total 1,335× acceleration from his first CPU algorithm to his best GPU algorithm, and finding four new path records.\[49\]
- **Other computations.** Andreas-Stephan Elsenhans (sole author, arXiv 2502.16743) [PP] tested random numbers with up to 10^10 decimal digits: 400 examples with 10^9 digits and one with 10^10 digits, the last taking 14 hours on a single Intel i7-12700 core. All reached 1; as he writes, "This does not prove the conjecture." This is sampling, not proof.
- **Limitation.** None of these computations is formally verified. Lean formalizations that depend on 2^71 take it as an explicit hypothesis, and kernel-checked direct verification in Lean reaches only tiny ranges: one repository reports n ≤ 393,216 [INF].\[50\] Verification below X raises the minimal possible counterexample to X. Its main theorem-producing role is as an input to cycle bounds, where each additional bit of X buys very little.

### 2.7 Generalizations

- **Conway's maps.** g(n) = a_i·n + b_i for n ≡ i mod p, with rational a_i, b_i. Conway (1972, "Unpredictable iterations") [PR] showed that whether orbits reach 1 is undecidable for this class, via FRACTRAN and Minsky machines.\[51\]\[52\] **Kurtz–Simon,** "The undecidability of the generalized Collatz problem," TAMC 2007, LNCS 4484, 542–553 [PR], proved that "every orbit reaches 1" is Π⁰₂-complete for this class.\[7\]\[8\]\[10\] Endrullis–Grabmayer–Hendriks (arXiv 0903.4366; CADE-22 2009) [PR] strengthened this: the uniform halting problem is Π⁰₂-complete even for FRACTRAN programs.\[53\]
- **3x+d.** Many d give multiple cycles. 3x−1 on positive integers has cycles through 1, 5 and 17; it is conjugate to 3x+1 on negative integers.\[10\]
- **qx+1 and Hasse/Matthews maps.** Markov-chain theory of generalized maps (Matthews, Leigh) [PR]. Tao-type theorems for the contracting regime (Gonçalves–Greenfeld–Madrid 2025) [PR]. Number-ring analogues (arXiv 2609.33018) [PP].\[16\]\[54\]
- **Function-field analogue.** For the F_2[x] "Collatz map," Inselmann (arXiv 2401.12781) [PP] proved average stopping time ~2·deg and an O(deg^1.5) worst-case bound.\[55\] This is a case where the analogue is solvable because carries disappear.
- **Mahler's 3/2 problem.** Z-numbers are ξ > 0 with frac(ξ(3/2)^n) < 1/2 for all n. Mahler (J. Austral. Math. Soc. 8 (1968)) [PR] conjectured that none exist. Flatto–Lagarias–Pollington (Acta Arith. 70 (1995) 125–147) [PR] proved Ω(p/q) > 1/q.\[56\]\[57\] The connection to Collatz is structural: both problems ask whether multiplication by 3/2 combined with a rounding/parity rule can sustain a non-generic digit pattern forever. A 2026 preprint (arXiv 2611.20344) [PP] makes the link explicit: Z-numbers would yield an increasing orbit of a Collatz-type map.\[57\]
- **Siegel's (p,q)-adic analysis.** USC PhD thesis 2022; arXiv 2412.02902 and 2007.15936 [PP]. For "Hydra maps," Siegel constructs a "numen" χ_H: Z_p → Z_q whose integer values at rational p-adic inputs are exactly the periodic points. Using a (p,q)-adic Wiener Tauberian theorem, he reformulates "x is periodic" as a density statement about translates of a Fourier transform.\[9\]\[58\]

---

## 3. Equivalent Reformulations and Their Usefulness

| Reformulation | Source | Useful so far? |
|---|---|---|
| Every n ≥ 2 has finite stopping time (descent) | Folklore; Terras 1976 | **Very.** The basis of all density results, from Terras to Tao and Mazur |
| Parity vectors ↔ residues mod 2^k; Q∞/Φ conjugacy on Z_2 | Terras 1976; Lagarias 1985; Bernstein 1994; Bernstein–Lagarias 1996 | **Very**, as a language. Gives the cycle equation and the rational-cycle classification; cannot see positivity |
| Cycle equation n(2^K − 3^m) = Σ 3^{·}2^{·} (Böhm–Sontacchi) | Böhm–Sontacchi 1978; Steiner 1977 | **Very** for cycles: reduces them to Diophantine approximation of log₂3 |
| Collatz graph is weakly connected / inverse tree covers N | Lagarias 1985; Applegate–Lagarias 1995 | **Moderately.** Gives predecessor-density bounds (x^0.84) |
| Termination of a string rewriting system | Zantema 2005; Yolcu–Aaronson–Heule 2023 | **Weakly.** Automated proofs of weakenings only\[59\] |
| Contractibility of an associated 2-complex | arXiv 1910.00931 [PP] | **No.** Mainly illustrates Π⁰₂-hardness of the generalized problem\[60\] |
| Binomial/Diophantine representation | Margenstern–Matiyasevich, Acta Arith. 91 (1999) [PR] | **No** progress |
| (p,q)-adic Wiener–Tauberian formulation | Siegel 2024 | **Unknown.** No new 3x+1 theorems yet |
| Π⁰₂ arithmetic sentence | Folklore; Lagarias | Explains why independence from PA is conceivable; no results |

The pattern is that reformulations which keep a handle on both 2-adic digits and size have produced theorems. Purely algebraic, logical or topological repackagings have not.

---

## 4. Known Barriers and Why They Hold

1. **The 2-adic (finite-residue) barrier.** Any argument that decides descent from n mod 2^k with k bounded, or more generally from finitely many 2-adic digits, must fail. The 2-adic integer −1 satisfies T(−1) = −1 and never descends. For every k, the residue class n ≡ −1 mod 2^k (n = 2^k·q − 1) takes k consecutive odd steps and grows by a factor of about (3/2)^k. So no finite sieve can cover all classes. This is why verification sieves and kernel-checked residue reductions shrink the open set but never empty it. One 2026 Lean pull request, for example, reduces descent to 190 residue classes mod 6912 [INF].\[61\] **Consequence:** a proof must use that n is a positive integer, an Archimedean fact, in an essential way.

2. **The 3x−1 / negative-integer barrier.** Statistically, 3x+1 on negative integers, equivalently 3x−1 on positive integers, is indistinguishable from 3x+1: same 2-adic dynamics, same random-walk drift, same Terras/Tao machinery. Yet it has three cycles. Tao's theorem therefore holds equally for 3x−1, where "almost bounded" does not mean "reaches 1." **Consequence:** no argument built only from distributional/mixing information about parity vectors can prove that 1 is the only cycle. Some arithmetic feature specific to +1 and positivity must enter.

3. **The "almost all" barrier (density methods).** Density and measure methods bound the size of the exceptional set, and a single divergent orbit or second cycle generates a set of density zero, so these methods are structurally unable to exclude it. Tao's logarithmic density is a further technical weakening forced by exp(O(√n)) errors.\[13\] Mazur's claimed natural-density upgrade, if correct, removes that technical weakening but not the structural one. Tao states that the statistical methods "seem to be unable to fully resolve the conjecture" [INF].\[11\]

4. **Heuristics and the 5x+1 contrast.** Random models distinguish 3x+1 from 5x+1 through drift: √3/2 < 1 < √5/2. What they cannot do is certify the absence of non-generic orbits. For 5x+1 the model predicts divergence of almost all orbits, yet the map also has cycles. The models describe typical behavior and say nothing about atypical behavior. A refinement of the folklore claim that "heuristics can't distinguish 3x+1 from 5x+1": they do distinguish typical behavior, but they are equally silent about exceptional orbits in both cases.

5. **Undecidability of the generalized problem (Conway; Kurtz–Simon).** The class of Conway maps is Turing-complete, and "all orbits reach 1" is Π⁰₂-complete across the class. **Why this is a barrier:** any proof technique that applies uniformly to all maps of this shape, using only that they are piecewise affine on residue classes, would decide a Π⁰₂-complete problem. That is impossible. So a proof must use properties specific to (2,3) and the constant +1. **What it does not say:** it does not make 3x+1 undecidable or independent; a single instance has a definite truth value. Gonçalves–Greenfeld–Madrid draw the same conclusion in the peer-reviewed literature: "in order to solve the Collatz conjecture one must use some special properties of the Collatz map." Tao's 2020 slides likewise say that any solution "must use special properties of the Collatz map Col that are not shared by general FRACTRAN programs."

6. **The Diophantine/computation barrier for cycles.** Cycle exclusion uses lower bounds for |K log 2 − m log 3| that are effective but weak (Rhin-type, polynomial in height). It also uses a minimal cycle element above the verification bound X. The excluded m grows only logarithmically in X. According to one informal re-run of Hercher's bootstrap, moving from m ≤ 91 to m ≤ 92 alone would require verification to about 2^73.9 [INF].\[62\] So computation plus Baker theory can never exclude all cycles; a structural argument is needed.

7. **The rewriting/matrix-interpretation barrier.** Yolcu–Aaronson–Heule proved that Zantema's unary string-rewriting encoding of Collatz admits no termination proof by natural matrix interpretations, even combined with dependency pairs (J. Autom. Reasoning 67 (2023); arXiv 2105.14697) [PR].\[59\]\[63\] The reason is that a natural matrix interpretation is a ranking function of restricted, essentially polynomially bounded algebraic shape. In unary, Collatz derivations from n have length that is not bounded by any such interpretation, because the system's behavior on long strings can be pumped. For their mixed-base binary/ternary system they do not prove impossibility; their slides list "proving the nonexistence of matrix interpretations of any dimension for the Collatz system" as an open direction.\[64\] **Folklore/conjecture, not theorem:** some expect that any termination certificate of this shape would amount to a polynomially describable ranking function, and that no such function exists for 3x+1.

8. **Proof-checker soundness (a 2026 meta-barrier).** Kernel-checked does not mean true. The July 2026 CollatzLean episode showed that both Lean's kernel and the independent Nanoda checker could be fooled, by unrelated bugs.\[5\]\[65\]\[66\] Any claimed formal resolution of Collatz now needs multiple independent checkers and human review of statements and axioms.

---

## 5. Formal Verification

**Statements**
- Google DeepMind's *formal-conjectures* repository contains Lean statements of the conjecture: FormalConjectures/Wikipedia/CollatzConjecture.lean and, since January 2026, ErdosProblems/1135.lean [INF].\[67\]\[68\] Erdős problem #1135 is the Collatz conjecture, listed as open; erdosproblems.com notes that Erdős called it "hopeless."\[69\]\[70\]

**Density theorems (Lean 4)**
- Terras's density-one theorem has been formalized several times [INF]:
  - Lech Mazur, *terras_density_one*: `HasNatDensity {n | ∃ k, accelerated^[k] n < n} 1`;\[71\]
  - marsgwar/collatz;\[72\]
  - visvirial/collatz-conjecture-lean;\[73\]
  - moreisee/collatz-conjecture-lean, which also covers Korec's theorem;\[50\]
  - azadveersingh/collatz-research.\[74\]
- Mazur reports a Lean formalization of Tao's almost-bounded-orbits theorem, "including formal counterparts of the main reductions and estimates" (Propositions 1.9, 1.11, 1.14, 1.17, Lemma 7.7, Proposition 7.8), as a precursor to his natural-density theorem [PP][AI].\[13\] If confirmed, this would be the most substantial Collatz formalization to date. It deserves independent audit: the statement fidelity of Tao's theorem in Lean is the critical point.
- Nashida (Zenodo 2026) gives a Lean-checked "strict improvement of the Terras-type bound for integers with long stopping times," conditional on a Bugeaud-type hypothesis and reusing Mazur's Rhin formalization [PP].\[75\]

**Cycle bounds (Lean 4)**
- Hercher's m ≤ 91 is formalized in Alick's repository (`Collatz.hercher_theorem`), in Sadeghi's Palomar entry, and in azadveersingh/collatz-research.\[10\]\[29\]\[74\] Extensions to 100, 101 and 111 are described in §2.2. All take Bařina's 2^71 and Rhin's linear-form bound as hypotheses [INF/PP][AI].

**Verified computation**
- Bounded convergence checks have been done by kernel reduction for small ranges only. One repository reports n ≤ 393,216 and derives a minimum nontrivial cycle length ≥ 1636 [INF].\[50\] No formally verified version of Bařina-scale computation exists.

**Coq/Rocq**
- The Coq Library of Undecidability Proofs (Forster, Larchey-Wendling et al.) formalizes FRACTRAN as an intermediate layer in its Coq proof of Hilbert's tenth problem (arXiv 2003.04604) [PR].\[76\]\[77\] That is the closest existing formalization to Conway's undecidability of generalized Collatz maps. We found no formalization of the Kurtz–Simon Π⁰₂-completeness theorem.

**Isabelle/AFP**
- We found no AFP entry on Collatz. Isabelle has formalizations of the DPRM theorem (Bayer et al., ITP 2019) [PR], which are relevant only to the logic side.\[77\]

**Automated termination**
- Yolcu–Aaronson–Heule's SAT-found matrix/arctic interpretations are machine-generated certificates for weakenings, not interactive-prover formalizations.

**Assessment.** Formalization has become cheap enough that AI agents now produce thousands of lines of Lean per week on Collatz. The binding constraints are statement fidelity, hypotheses smuggled in as assumptions, native/compiled evaluation outside the kernel, and kernel soundness. Many repositories are commendably explicit that they do not prove the conjecture.\[74\]\[78\] Some others claim "complete and verified" proofs; these have no expert support and should be disregarded.\[79\]

---

## 6. The 2024–2026 AI-Assisted Wave: Claims, Verifications, Refutations

| Item | What was claimed | What happened | Verdict |
|---|---|---|---|
| **CollatzLean (Ramana Kumar, 25 Jul 2026)** [INF][AI] | Sorry-free, axiom-free Lean proof of `¬ Collatz.Conjecture` (∃ n that never reaches 1), with no explicit witness; double-checked by the Nanoda kernel\[66\]\[80\] | Kiran Gopinathan reduced it to a short proof of False on 28 Jul (Lean issue #14576): a missing check for nested inductive types with phantom parameters. The fix shipped about an hour after the report.\[81\] Nanoda accepted it because of a separate bug of its own.\[66\] De Moura's postmortem counts five kernel and two runtime soundness bugs, fixed by Lean v4.33.1 (21 Aug), per secondary reporting.\[4\]\[5\] Lawrence Paulson's blog (30 Jul 2026): "Unfortunately, the proof is wrong. It exploited a bug in the Lean kernel."\[82\] Community reading: a deliberately packaged soundness exploit | **Refuted** (not a mathematical claim)\[66\] |
| **Mazur, natural density + log-time** [PP][AI] | Natural-density-one set reaches below f(N) within 436·log N steps; Lean-checked; Lean formalization of Tao's theorem | No refereeing yet; cited by several follow-up preprints | **Plausible, unrefereed** |
| **Mazur, x^0.90 predecessor bound** [PP][AI] | π_a(x) ≥ C·x^0.901 via huge LP certificate | Cited in arXiv 2608.27617 as "unrefereed"; x^0.84 "remains the published record" | **Plausible, unrefereed**\[36\] |
| **m-cycle bounds 95–111** (Wang; Sadeghi et al.; Alick; Marshall) [PP/INF][AI] | No m-cycles for m up to 95/100/101/111 | Kernel-checked modulo stated hypotheses (2^71 and Rhin), except where compiled evaluation is used; Wang's earlier version criticized for an error | **Likely correct, unrefereed** |
| **Lau / Banthia explicit positive density** [PP][AI] | Explicit (absurdly small) positive density reaching 1 in O(log n) steps; Lean-verified | Registry/preprint only | **Unrefereed**; conceptually unsurprising\[10\] |
| **Charton–Narayanan, arXiv 2511.10811** [PP] | Transformers predict "long Collatz steps" with 99.7% accuracy in bases 24 and 32, but 37% and 25% in bases 11 and 3. Models learn residue classes mod 2^p sequentially and get <1% on the rest\[83\] | Machine-learning interpretability result, consistent with Terras's structure | **Valid, but not about the conjecture's truth** |
| **AlphaEvolve** (Georgiev, Gómez-Serrano, Tao, Wagner, arXiv 2511.02864; PNAS) [PR] | 67 problems across analysis, combinatorics, geometry and number theory\[84\] | We found no evidence that Collatz itself was attacked or advanced | **Not applicable** |
| **Chang, "Exploring Collatz Dynamics with Human-LLM Collaboration," arXiv 2603.11066** [PP][AI]\[47\] | Long LLM-assisted exploration; conjectures "computational irreducibility" | Explicitly "not a proof" | **Exploratory**\[47\]\[52\] |
| **Assorted "proofs"** (e.g., arXiv 2309.09991; GitHub repos claiming "complete and verified" Lean proofs; ccchallenge.org entries) [INF] | Full proofs\[79\]\[85\] | No expert acceptance; typical flaws are circular tree-coverage arguments or statistics-to-all leaps | **Unverified / rejected** |

**Skeptical summary.** The verifiable AI contributions are mechanization and bookkeeping: formalizing known theorems, pushing constants and certificates, and running large exact computations with machine-checked soundness of the checkers. These are useful, and they lower the cost of auditing. No AI-originated idea has yet changed the structure of the problem. The most dramatic headline was a security exploit, not mathematics. Also note the selection effect: AI-assisted Collatz artifacts are flooding GitHub and new preprint servers (Hexagon, Palomar Registry, aixiv), and refereeing has not kept pace.

---

## 7. Divergent, Minority, and Abandoned Approaches

**Considered underexplored or promising (opinions flagged):**
- **Fine-scale mixing and Diophantine input into Tao's framework.** Tao himself pointed to fine-scale mixing of the random affine map and Baker-type control of log 3/log 2 as missing inputs. Mazur's work shows that Rhin's bound can be inserted productively.\[13\] This is the most mainstream "next step," aimed at natural density and quantitative strength, not at "all."
- **Measure rigidity / ×2×3 analogies.** In the author's assessment, and as folklore, the closest well-developed theory is the Furstenberg ×2,×3 problem and Rudolph-type measure rigidity. A divergent Collatz orbit would be a highly non-generic joint 2-adic/real digit pattern, and rigidity theorems constrain exactly such patterns for invariant measures. No one has made this connection rigorous for Collatz.
- **(p,q)-adic analysis** (Siegel). This is a genuinely new analytic language with Tauberian tools. It has not yet produced a new theorem about 3x+1, and the main claims are in a long, unrefereed thesis-turned-preprint.\[58\]
- **Function-field and number-ring analogues** (Inselmann's F_2[x]; arXiv 2609.33018). These test which features matter. In F_2[x] there are no carries, and the problem becomes tractable, which suggests that carry propagation in multiplication by 3 is the crux.
- **Mahler Z-numbers / (3/2)^n mod 1.** This sister problem has the same flavor. Progress on either would likely transfer insight to the other.
- **Continuous and analytic extensions** (Chamberland 1996 real-line extension; "Collatz evolution flows," arXiv 2511.17650 [PP]; operator-theoretic approaches). These are mostly of expository value so far.

**Tried and largely abandoned (and why):**
- **Residue-class sieving as a proof strategy.** It fails by the 2-adic barrier: the classes near −1 never close. It survives only as a computational accelerator.
- **Uniform methods for all generalized maps.** Ruled out by Conway and Kurtz–Simon.
- **Unary rewriting encodings with natural matrix interpretations.** Proved impossible by Yolcu–Aaronson–Heule.\[86\]
- **Pure tree-coverage ("the inverse tree contains every integer") arguments.** These appear in most crank proofs. They typically assume what they need to prove: that every branch eventually reaches every residue class with no cycles or escapes.
- **Brute-force growth of the verification bound to settle cycles.** Logarithmic returns, as explained in Barrier 6.

---

## 8. SAT/SMT, Rewriting Systems, and Termination Provers in Detail

- **Encoding.** Yolcu, Aaronson and Heule, "An Automated Approach to the Collatz Conjecture" (CADE-28, 2021; J. Autom. Reasoning 67 (2023); arXiv 2105.14697) [PR], build a string rewriting system over a mixed binary/ternary alphabet.\[59\]\[87\] Rules implement division by 2 and the 3x+1 step locally, with carries moving as symbols. They prove that termination of this system is equivalent to the Collatz conjecture.\[59\]
- **Method.** They search for matrix interpretations over the naturals, and arctic (max-plus) interpretations, with SAT solvers. An interpretation that decreases strictly on every rule proves termination. Following their slides, one that decreases strictly on one rule and weakly on the others removes that rule.\[64\]
- **Results:**
  - automated termination proofs for all 11 subsystems obtained by deleting one rule from their system T;\[88\]
  - for another 11-rule system S, all but two subsystems;\[88\]
  - proofs for several generalized-Collatz variants, including a Farkas variant via a 5-dimensional arctic interpretation;\[86\]
  - the impossibility theorem for the unary system (Barrier 7).
  - They observe that some weakenings need relatively large interpretations, and argue that with more resources the method "has the potential to scale."\[87\]\[88\]
- **Follow-ups.** Yolcu's WST 2021 paper, "Mixed base rewriting for the Collatz conjecture" [PR], explores alternative encodings.\[89\] 2026 GitHub projects re-run termination searches [INF]. We found no published follow-up that proves a stronger Collatz weakening or extends the impossibility result to the mixed-base system. The authors' stated open directions are:
  - nonexistence of interpretations of any dimension;
  - moving to term rewriting;
  - injecting problem-specific knowledge.\[64\]
- **Assessment.** The approach is honest and well-engineered. It also usefully converts "is there a simple certificate?" into a precise question. But a matrix/arctic interpretation is a ranking function of very restricted form. For Collatz, any ranking function must certify descent along orbits whose lengths fluctuate wildly with n's digits. It would be surprising if such a function existed in bounded dimension, though this is unproven. SMT solvers have been used only for local lemmas and certificates, for example in cycle-bound checkers, not for global strategies.

---

## 9. Assessment: Where the Bottleneck Is and What a New Idea Must Do

**The bottleneck.** Every successful technique controls the statistics of parity sequences: Terras via exact equidistribution mod 2^k, Tao via approximate equidistribution of 3-adic Syracuse variables, Krasikov–Lagarias via averaged inequalities. Every barrier shows that statistics are compatible with an exceptional orbit:
- the 2-adic point −1;
- the 3x−1 cycles;
- density-zero sets;
- the Π⁰₂-hardness of the generalized family.

What is missing is a **pointwise rigidity principle**. Such a principle would say that a positive integer cannot have a parity sequence whose density of odd steps stays at or above log 2/log 3, the threshold for non-descent, forever. Equivalently, the binary digits of the numbers 3^j·n + (correction terms) cannot conspire indefinitely. This is a "digits of 3^j in base 2" problem. It sits next to famously open problems such as the equidistribution of (3/2)^n mod 1 and Mahler's Z-numbers. That suggests Erdős's remark, as quoted by Lagarias (Amer. Math. Monthly 92 (1985), p. 3), that "Mathematics is not yet ready for such problems" is still an accurate description.

**What a new idea would need to do** (the author's view, consistent with the barriers above):
1. **Use positivity and integrality jointly with the 2-adic structure.** Any argument that is invariant under replacing Z_{>0} by Z_2, or 3x+1 by 3x−1, is doomed. Plausible vehicles are Archimedean height functions coupled to 2-adic valuations, as in Diophantine approximation, or a ×2/×3-type rigidity theorem for orbit closures.
2. **Turn quantitative mixing into a statement about single orbits.** Tao's Fourier decay gives mixing on average. A pointwise analogue would resemble proving normality of specific numbers, which is open in every interesting case. A realistic intermediate target is ruling out divergent orbits whose odd-step density is bounded away from the critical value: exponentially fast escape.
3. **For cycles, replace computation by structure.** A theorem forcing every cycle to have a minimum at least exp(c·m), with c large enough to beat the Baker bounds, would end the cycle question. Current local arguments (two-rise, three-rise) are inching in this direction.

**Bottom line.** Expect continued incremental progress in 2027: refereeing of the 2026 natural-density and cycle claims, more Lean formalization, and exponents edging toward 1. A resolution would require a conceptual import from ergodic rigidity or transcendence theory of a kind that no current program, human or AI, has demonstrated.

---

## Caveats

- **Very recent material.** Many 2026 items cited here are unrefereed, AI-assisted, and hosted on GitHub or new preprint platforms (Hexagon, Palomar Registry, proofatlas.ai, aixiv). Their status could change quickly. MathWorld's Collatz entry, last modified 2026-12-11, is itself secondary and summarizes several of these claims [INF].\[10\]
- **Conflicting details.**
  - Author lists for the m ≤ 100 Lean paper differ between indexes (Sadeghi–Ma–Pasumarthi vs. Pasumarthi–Sadeghi–Walker).\[10\]\[27\]
  - Marshall's announcement mentions a "previous record 104" that we could not trace.\[31\]
  - Secondary sources disagree on whether Marshall's theorem assumes only Bařina's computation or also Rhin's bound. The README theorem takes both as hypotheses.\[21\]\[90\]
- **Cycle length.** Hercher's ≥1.375·10^11 odd terms implies a total cycle length of roughly 3.5·10^11 or more, since length ≈ K(1 + log₂3). That is our inference, not a published statement. Another figure, ≥217,976,794,617, is attributed to a convergent-based bound in secondary sources.\[91\]\[92\]
- **Kumar episode.** The secondary reports of the kernel-bug details (bug counts, version numbers) come from news and blog coverage of de Moura's postmortem. We did not read the postmortem directly.
- **Status labels.** Peer-reviewed status for older classical results (Steiner 1977, Allouche 1979, Böhm–Sontacchi 1978) is based on standard bibliographic knowledge (Lagarias's annotated bibliographies, arXiv math/0309224 and math/0608208, and The Ultimate Challenge, AMS 2010), not on fresh retrieval in this survey.

## Sources

1. [An AI-assisted 'falsification of the Collatz conjecture' was found to be invalid, having exploited a kernel bug in Lean. - GIGAZINE](https://gigazine.net/gsc_news/en/20260803-collatz-lean-kernel-bug/)
2. [T. Tao and the Syracuse conjecture](https://euromathsoc.org/magazine/articles/64)
3. <https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf>
4. [Lean Proof Found To Be False • Physics Forums](https://www.physicsforums.com/threads/lean-proof-found-to-be-false.1086465/)
5. [AI Brief, 11 October 2026: a bug that disproved Collatz, and a ranking that rests on a frozen score · Muhammad Ahmed](https://muhammad-ahmed.com/blog/ai-brief-a-bug-that-disproved-collatz/)
6. [\[PDF\] Bounds for the 3x+1 problem using difference inequalities](https://www.semanticscholar.org/paper/Bounds-for-the-3x%2B1-problem-using-difference-Krasikov-Lagarias/1d3dc5f3c8f27424af3bc228b1417840e3d8e636)
7. [(PDF) The Undecidability of the Generalized Collatz Problem](https://www.researchgate.net/publication/220908329_The_Undecidability_of_the_Generalized_Collatz_Problem)
8. [The Undecidability of the Generalized Collatz Problem](https://link.springer.com/chapter/10.1007/978-3-540-72504-6_49)
9. [\[2412.02902\] \$\\left(p,q\\right)\$-adic Analysis and the Collatz Conjecture](https://arxiv.org/abs/2412.02902)
10. [Collatz Conjecture -- from Wolfram MathWorld](https://mathworld.wolfram.com/CollatzConjecture.html)
11. [The Notorious Collatz conjecture](https://terrytao.wordpress.com/wp-content/uploads/2020/02/collatz.pdf)
12. [Polylogarithmic Descent for Almost All Collatz Orbits in Natural Density](https://hexagonmath.org/pdf/2610.00299v1)
13. <https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf>
14. [For any function f tending to infinity, almost all N in logarithmic density have Collatz orbit minimum below f(N).](https://minerval.ai/claims/bcd6de2a-cd19-4988-a30a-0025b35ce4b3)
15. [arXiv:2111.06170v2 \[math.DS\] 20 Nov 2022 GENERALIZED COLLATZ MAPS WITH ALMOST](https://arxiv.org/pdf/2111.06170)
16. [Generalized Collatz Maps with Almost Bounded Orbits - Bar-Ilan University](https://cris.biu.ac.il/en/publications/generalized-collatz-maps-with-almost-bounded-orbits/)
17. [\[2402.03276\] An approximation of the Collatz map and a lower bound for the average total stopping time](https://arxiv.org/abs/2402.03276)
18. [An approximation of the Collatz map and a lower bound for the average total stopping time](https://arxiv.org/pdf/2402.03276)
19. [Contents](https://arxiv.org/html/2611.39424)
20. [Natural-Density Collatz Descent to a Stretched-Logarithmic Scale](https://aixiv.science/pdf/aixiv.260807.000002v1.5.pdf)
21. [New Collatz conjecture claim by Brian Daley, not yet refereed](https://vibemathlab.com/news/collatz-conjecture-m-cycles-130-density-claim-2026-12)
22. [The 3x+1 Problem: An Annotated Bibliography, II (2000-2009)](https://arxiv.org/pdf/math/0608208)
23. [There are no Collatz-m-Cycles with \$m\\leq 91\$](https://arxiv.org/pdf/2201.00406)
24. [23 11 Article 23.3.5 Journal of Integer Sequences, Vol. 26 (2023), 2 3 6 1 47](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)
25. [Histoire de la conjecture de Collatz / Syracuse — Timeline 1937-2026](https://collatz-lab.org/histoire/)
26. [(PDF) NON-EXISTENCE OF COLLATZ m-CYCLES FOR m ≤ 95](https://www.researchgate.net/publication/408180567_NON-EXISTENCE_OF_COLLATZ_m-CYCLES_FOR_m_95)
27. [Mechanized Padé Linear-Form Bounds and Verified 2-Adic Certificates for Collatz m-Cycles (m \<= 100) in Lean 4 — Rama Kumar Pasumarthi, Hamed Sadeghi, et al. · Hexagon (2026)](https://globalresearchspace.com/space?star=W7247357927)
28. [Étude 39 : audit cycles non triviaux, corrigendum Hercher et borne prépubliée m≤94 · Issue #11 · hsirven1/syracuse\_search · GitHub](https://github.com/hsirven1/syracuse_search/issues/11)
29. [GitHub - justinalick/collatz-m-cycles-101-lean: Lean 4 proof that every nontrivial Collatz cycle has at least 102 local minima, assuming verification to 2^71 and Rhin's bound on log₂3. · GitHub](https://github.com/justinalick/collatz-m-cycles-101-lean)
30. [Release v1.0: m \<= 111 (Lean), m \<= 127 computed · LeeMarshall1113/collatz-m-cycles · GitHub](https://github.com/LeeMarshall1113/collatz-m-cycles/releases/tag/v1.0)
31. [Abe\_Lincoln1865 on X: "New result: no nontrivial Collatz cycle has ≤111 local minima, machine-checked in Lean 4 (previous record 104). New “three-rise” method; computed further to 127. https://t.co/s1sSr2EMmE Builds on @justinalick’s Lean proof" / X](https://x.com/Lincoln1865Abe/status/2114401699880132633)
32. [GitHub - Abd0r/collatz-m-cycles-launch-gate: No nontrivial Collatz m-cycles for m \<= 126 via hybrid 5-/4-/3-/2-step 2-adic inverse Launch-Gates and 3-adic backward termination (paper, Lean 4 + Palomar, Metal GPU, outward-interval certificates) · GitHub](https://github.com/Abd0r/collatz-m-cycles-launch-gate)
33. [The 3x + 1 Conjugacy Map](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13)
34. [Can. J. Math. Vol. 48 (6), 1996 pp. 1154-1169 THE 3x + 1 CONJUGACY MAP](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6975BB4A8C46CF6842217043AAF9EC13/S0008414X0004606Xa.pdf/3x_1_conjugacy_map.pdf)
35. [Pseudoperiodicity and the 3𝑥+1 Conjugacy function](https://arxiv.org/html/1102.5547)
36. [Wirsching's Positive-Predecessor-Density Program: Proofs of Conjectures 1 and 3](https://arxiv.org/pdf/2608.27617)
37. [EUDML | Bounds for the 3x+1 problem using difference inequalities](https://eudml.org/doc/278462)
38. [Minerval · an open repository of claims](https://minerval.ai/claims/a58aff8b-659f-456c-850c-424e1f004651)
39. [1Introduction](https://arxiv.org/html/math/0205002v1)
40. [\[math/0205002\] Bounds for the 3x+1 Problem using Difference Inequalities](https://arxiv.org/abs/math/0205002)
41. <https://www.proofatlas.ai/papers/collatz-predecessor-090/Mazur_Certified_x090_Lower_Bounds_for_Collatz_Predecessor_Sets_v2.pdf>
42. [GitHub - msharpe248/collatz: Machine-verified results on the 3x+1 problem (Lean 4): density exponent 0.8676 beating the 2003 Krasikov-Lagarias record, no-go theorems, the word-complexity ladder · GitHub](https://github.com/msharpe248/collatz)
43. [First scoreboards: TERRAS-EXP and MCYCLES by bohemian-miser · Pull Request #41 · bohemian-miser/solve-collatz · GitHub](https://github.com/bohemian-miser/solve-collatz/pull/41)
44. [Stochastic Models for the 3x+1 and 5x+1 Problems](https://arxiv.org/pdf/0910.1944)
45. [\$\\left(p,q\\right)\$-adic Analysis and the Collatz Conjecture](https://arxiv.org/pdf/2412.02902)
46. [Improved verification limit for the convergence of the ...](https://d-nb.info/1370796994/34)
47. [Collatz Conjecture and AI: Could AI Solve It Next?](https://www.effortlessmath.com/blog/collatz-conjecture-ai/)
48. [Convergence verification of the Collatz problem](https://pcbarina.fit.vutbr.cz/)
49. [The Collatz Conjecture Challenge](https://ccchallenge.org/)
50. [GitHub - moreisee/collatz-conjecture-lean: Lean 4 + Mathlib4 formalization of the Collatz (3n+1) conjecture literature: probability, p-adic/3-adic dynamics, cycle obstructions, number fields, and computability barriers (full conjecture remains open). · GitHub](https://github.com/moreisee/collatz-conjecture-lean)
51. [On the Collatz general problem \$qn+1\$](https://arxiv.org/pdf/2005.00346)
52. [Exploring Collatz Dynamics with Human-LLM Collaboration](https://arxiv.org/pdf/2603.11066)
53. [Complexity of Fractran and Productivity](https://arxiv.org/html/0903.4366)
54. [Almost-Boundedness of Collatz-Type Maps on Number Rings via Archimedean Methods](https://arxiv.org/pdf/2609.33018)
55. [\[2401.12781\] On the average stopping time of the Collatz map in \$\\mathbb{F}\_2\[x\]\$](https://arxiv.org/abs/2401.12781)
56. [Z-number - Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Z-number)
57. [Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph](https://arxiv.org/pdf/2611.20344)
58. [left(p,qright)-adic Analysis and the Collatz Conjecture · Pith Review](https://pith.science/paper/2412.02902)
59. [\[PDF\] An Automated Approach to the Collatz Conjecture](https://www.semanticscholar.org/paper/An-Automated-Approach-to-the-Collatz-Conjecture-Yolcu-Aaronson/b1f14f71f0782232b84abd84af13a65752b1daee)
60. [Iteration of functions and contractibility of acyclic 2-complexes](https://arxiv.org/html/1910.00931v2)
61. [Erdos1135.erdos\_1135.R1 by STARDUSTLC666 · Pull Request #3290 · GuillaumeBAUD-coder/open-math-agents · GitHub](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3290)
62. [GitHub - egbenedict/collatz-research: Collatz conjecture research workspace: cycle bounds, Fourier decay numerics, rewriting termination search · GitHub](https://github.com/egbenedict/collatz-research)
63. [An Automated Approach to the Collatz Conjecture](https://emreyolcu.com/research/rewriting-collatz.pdf)
64. [An Automated Approach to the Collatz Conjecture](https://emreyolcu.com/talks/rewriting-collatz.pdf)
65. [When the Proof Checker Becomes Part of the Experiment](https://4m4.it/posts/when-the-proof-checker-becomes-part-of-the-experiment/)
66. [An AI 'Disproof' of Collatz Slipped Past Two Proof Checkers · AI Bacon](https://aibacon.net/posts/lean-kernel-soundness-bug-ai-collatz-disproof-two-checkers.html)
67. [formal-conjectures/FormalConjectures/ErdosProblems/1135.lean at main · google-deepmind/formal-conjectures · GitHub](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1135.lean)
68. [Collatz formalization doesn't show up on Erdos 1135 · Issue #1625 · google-deepmind/formal-conjectures · GitHub](https://github.com/google-deepmind/formal-conjectures/issues/1625)
69. [1135 Discussion Thread](https://www.erdosproblems.com/forum/thread/1135)
70. [Open problems · insoluta](https://insoluta.io/problems?area=Number+theory&curation=all)
71. [GitHub - lechmazur/terras\_density\_one: A Lean Formalization of Terras's Finite-Stopping-Time Density-One Theorem (Collatz) · GitHub](https://github.com/lechmazur/terras_density_one)
72. [GitHub - marsgwar/collatz: Classical Collatz results formalized in Lean 4 · GitHub](https://github.com/marsgwar/collatz)
73. [GitHub - visvirial/collatz-conjecture-lean: Lean 4 + Mathlib formalization of partial results on the Collatz (3x+1) conjecture: kernel-checked verification, cycle bounds, densities, and the 2-adic theory · GitHub](https://github.com/visvirial/collatz-conjecture-lean)
74. [GitHub - azadveersingh/collatz-research: Lean 4 formal proofs on the Collatz problem: every nontrivial cycle has \>= 92 local minima (Hercher + corrigendum), Korec 1994 density theorem, and more. Not a proof of the conjecture. · GitHub](https://github.com/azadveersingh/collatz-research)
75. [GitHub - harappa/collatz-terras-bound-improvement: New preprint: we beat the Terras-type bound for integers with long Collatz stopping times. Lean-checked, given Bugeaud's theorem. · GitHub](https://github.com/harappa/collatz-terras-bound-improvement)
76. [(PDF) Hilbert's Tenth Problem in Coq (Extended Version)](https://www.researchgate.net/publication/359002904_Hilbert's_Tenth_Problem_in_Coq_Extended_Version)
77. [Hilbert's Tenth Problem in Coq (Extended Version)](https://arxiv.org/pdf/2003.04604)
78. [GitHub - EvanOman/collatz-lean: Lean 4 + Mathlib4 formal research program on the Collatz conjecture (4,826 kernel-checked theorems across 94 modules) · GitHub](https://github.com/EvanOman/collatz-lean)
79. [collatz · GitHub Topics · GitHub](https://github.com/topics/collatz?l=lean&o=desc&s=forks)
80. [AI-Assisted Attempt to “Disprove” the Collatz Conjecture Fails; Lean 4.32.2 Fixes Kernel Vulnerability - AIEZZ](https://www.aiezz.com/en/news/news-c01be55dbd36ec1cd6980742)
81. [A False “Refutation” of the Collatz Conjecture Exposed a Bug in Lean's Kernel — elph.ru](https://elph.ru/en/news/lozhnoe-oproverzhenie-gipotezy-kollattsa-obnazhilo-bag-v-iadre-lean/)
82. [Why is it all in the kernel?](https://lawrencecpaulson.github.io/2026/07/30/Collatz.html)
83. [\[2511.10811\] Transformers know more than they can tell -- Learning the Collatz sequence](https://arxiv.org/abs/2511.10811)
84. [\[2511.02864\] Mathematical exploration and discovery at scale](https://arxiv.org/abs/2511.02864)
85. [The Proof of the Collatz Conjecture](https://arxiv.org/pdf/2309.09991)
86. [An Automated Approach to the Collatz Conjecture — Lacuna](https://lacuna.tiptreesystems.com/work/an-automated-approach-to-the-collatz-conjecture/wrk_b937446238abe81d876472b6e1670220)
87. [An Automated Approach to the Collatz Conjecture (Explorations with Rewriting](https://arxiv.org/pdf/2105.14697)
88. [An Automated Approach to the Collatz Conjecture⋆ Emre Yolcu1 , Scott Aaronson2,](https://www.cs.cmu.edu/~mheule/publications/collatz.pdf)
89. [Mixed Base Rewriting for the Collatz Conjecture Emre Yolcu £](https://www.cs.cmu.edu/~mheule/publications/WST21.pdf)
90. [GitHub - LeeMarshall1113/collatz-m-cycles: Collatz m-cycles: no cycle with m \<= 110 local minima (Lean 4, kernel-checked); m \<= 127 computed. AI-generated. Private pre-release. · GitHub](https://github.com/LeeMarshall1113/collatz-m-cycles)
91. [Page 1 The Collatz conjecture](https://theoremoftheday.org/MathsStudyGroup/ADF-Collatz.pdf)
92. [Day 08: Open Problems & Known Results Table — Ayazelrico](https://collatz-computational-research.ayazelrico.com/day-08.html)
