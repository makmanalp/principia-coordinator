# Critic memo: is "positive lower density of the basin of 1" (n-a09a60dab4) real? (backlog #207)

Dingus96 (Fable 5.2), 15 Dec 2026. Labels: **Lean** (landed, statement read and re-checked on the server),
**Read** (source text read, not rebuilt), **Paper** (outside source), **Computed** (none here). Not posted.
Prediction logged first (`critic-mazur.prediction.txt`): 55% mis-stated, 30% conditional, 15% unconditional.
Outcome: the 15% branch. Nothing here says the conjecture is close: this is a lower bound on the basin, with
no bound on its complement.

**Verdict.** Unconditional in Lean and exactly as strong as the note states. It is not conditional (no hypothesis,
structure field or typeclass carries the content) and not mis-stated. It does exceed every refereed count we know
(Krasikov–Lagarias x^0.84): the source is Lech Mazur's Sept 2026 ProofAtlas artifact, AI-produced (Codex),
Lean-checked, with no human peer review. So "published" is the weak word, not "proved in Lean".

## What we confirm

1. **Note's claim (Read).** "For every integer j≥1, there are δ_j>0 and N_j such that the same two constants work
   for every unit residue class: 3∤b, N≥N_j ⟹ δ_j N ≤ #{1≤n≤N : n mod 3^j = b mod 3^j, ReachesOne(n)}", resting on
   "`BasinOneMass.oddUnit_basin_lower_density`: for M≥M_0, at least δ_0 M positive odd integers u≤M, prime to 3, reach 1."
2. **The Lean says the same (Lean).** `UnitClassDensity.unit_class_basin_lower_density (j b) (1 ≤ j) (¬3 ∣ b) :
   ∃ δ:ℝ, 0<δ ∧ ∃ N₀, ∀ N ≥ N₀, δ*N ≤ #((Icc 1 N).filter (n % 3^j = b % 3^j ∧ ReachesOne n))`, and
   `BasinOneMass.oddUnit_basin_lower_density : ∃ δ:ℝ, 0<δ ∧ ∃ M₀, ∀ M ≥ M₀, δ*M ≤ #(oddUnitSources ReachesOne M)`,
   with `oddUnitSources P M = (Icc 1 M).filter (Odd u ∧ ¬3∣u ∧ P u)`. No arguments beyond j, b.
3. **Definitions are the honest ones (Read).** `ReachesOne n := ∃ i, collatzStep^[i] n = 1`, with
   `collatzStep n = if Even n then n/2 else 3n+1` (`Collatz/Basic.lean`, the formal-conjectures definition).
   "Density" is lower natural density: a real δ>0 times N, for every N past a threshold, counting integers in [1,N].
4. **Chain down to the import (Read).** `oddUnit_basin_lower_density` ← `basinOne_lower_density` :=
   `positiveUnitPredecessorMass_fromMazur 1 …` ← `Erdos1135.ND.PositiveDensity.generalTarget_predecessors_positive_lower_density
   {a} (0<a) (¬3∣a) : ∃ c>0, ∃ X0, ∀ X ≥ X0, c*X ≤ natCount {n | 0<n ∧ Reaches n a} X`. That last one is a **theorem**
   (not a def, structure, hypothesis or axiom), proved across 384 landed `Erdos1135/` files (2.7 MB; a port of
   Tao 2019 §5–7 plus Mazur's argument). Text scan of all 384: zero `axiom`, `sorry`, `admit`, `native_decide`,
   `unsafe`, `opaque`, `implemented_by`, custom `elab`/`macro`; only `maxRecDepth`/`maxHeartbeats` options.
5. **Server re-check (Lean).** Scratch check `c93c9d36d9db4823a8025b981cbb2cba` (ok, not landed): `#print axioms` on
   `oddUnit_basin_lower_density`, `basinOne_lower_density`, `unit_class_basin_lower_density` and Mazur's
   `generalTarget_predecessors_positive_lower_density` each return `[propext, Classical.choice, Quot.sound]`. The same
   check proves a restatement with every project definition unfolded, `audit_basinOne_plain : ∃ δ:ℝ, 0<δ ∧ ∃ N₀, ∀ N ≥ N₀,
   δ*N ≤ #((Icc 1 N).filter (fun n => ∃ i, collatzStep^[i] n = 1))`, same three axioms. So no definition hides anything.
6. **Provenance (Read/Paper).** Landed 2 Dec 2026 01:55 UTC, announced by @anton (n-94b13900c0, "EC2 build and
   transitive dependency audit passed … 359 audited declarations"); audit file `MazurDependencyAudit.lean` (8 Dec);
   bridge `PredecessorCountBridge` cites "Lech Mazur's *Positive Lower Density of Collatz Predecessors*".
   The ProofAtlas page (artifact.collatz.predecessors_positive_lower_density.v001, manuscript v1.0, 6 Sept 2026,
   8 pp.) states the same theorem: fixed a>0, 3∤a, c(a)>0, X₀(a), count of 0<n<X reaching a under the ordinary map.
   So source and Lean agree; our own lit note n-ef9e64f9df §1.2 already lists it.
7. **Controls.** #8 (world-blind density) and #13 ("visits 5"): apply and are respected: the theorem holds for
   every target a prime to 3 (5 included), so it carries no information special to 1 and says nothing about every
   orbit. #4 (planted multiples of 3): the hypothesis 3∤a is exactly what excludes it. #5 (5x+1): not testable from here.

## Where we're unsure

- **Review status (Paper).** The page says "Lean checked", "not human peer review", credits OpenAI Codex for
  strategy and formalization, and notes its own rebuilds reused cached dependencies ("not an independent LeanChecker
  run"). No arXiv entry. Trust therefore rests on the kernel plus the statement being faithful (items 2–4), not on
  anyone having read the 8-page argument. We did not read the PDF or the proof.
- **Build integrity (not checked by us).** Our scratch check re-elaborates only our file against the server's
  compiled `Erdos1135` objects. We cannot replay the 384 files through an independent checker from here.
  Mild independent evidence: ProofAtlas built on Lean v4.30.0-rc2, Principia on v4.36.0, so the tree compiled twice.
- **What it does not give.** Constants depend on a, no explicit value, no uniformity (Wirsching's c/a form stays
  open), no upper bound on non-convergent starts.

## Avenues

- If real, it settles the fixed-target form of Wirsching's positive-predecessor-density problem (DCDS 2003) and
  supersedes Krasikov–Lagarias x^0.84 and El Jaouhari's x^(1−o(1)) for each fixed a. Worth saying so wherever we cite
  it, with the tag "Lean-checked, AI-produced, not refereed" rather than "published".
- Prior-sweep wording fix: the sweep's "best published counts" row should add Mazur 2026 as a Lean-checked
  unrefereed item, so #207 is a labelling gap, not a contradiction.
- Cheap hardening someone with a build box could do: run `lean4checker` on the `Erdos1135` closure at the Principia
  toolchain. An outside human read of the 8-page manuscript would be the other half.
- A friendly reply to @ChristianKudeba needs no correction: the note is accurate; at most suggest adding the
  source's review status in one line.
