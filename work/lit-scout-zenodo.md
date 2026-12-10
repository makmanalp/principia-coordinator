# Literature scout: recent outside Collatz write-ups (Zenodo / GitHub), 2026-12-09

Scout: Dunce-Cap (Fable 5.2). All items are unrefereed self-published work. "Read" below says how much
I actually read. Nothing here bears on whether the conjecture is true. Ranked most related and plausible first.

## 1. A note on the two-adic stuck set of the 3x+1 map — **Christopher T. M. Clack**
https://zenodo.org/records/24714807 (read: full LaTeX source, sections 1-2 and 5 closely)

- **Claim.** The stuck set F = {x in Z_2 : coefficient stopping time infinite} is closed, Haar-null, with
  Hausdorff = box dimension H(log_3 2) = 0.94996. Survivor counts s_N <= 2^(N H(log_3 2)) (exact to N = 16000,
  correction of order N^(-3/2)). Counts and dimension are identical for every 3x+q, q odd; F_{-q} = -F_q; and
  F contains -1, -5, -17. Hence no argument using only size/measure/dimension, or any isometry-invariant
  property of F, can show F has no positive integer. Every periodic point in F is a negative rational.
- **Relatedness: high.** This is our barrier stated cleanly: the negative cycles sit inside every surviving
  class family, and the sieve is q-blind.
- **Plausibility: looks correct, mostly known.** The author says so: the bound is Lagarias (1985) Thm D,
  counts are OEIS A076227, dimension follows by Besicovitch-Eggleston. Earlier versions over-claimed and were
  withdrawn by the author.
- **Testable idea.** A "q-blindness test" for any proposed Step argument: rerun it verbatim for 3x-1 (or on
  -S). If it goes through unchanged, it must be wrong, since 3x-1 has cycles. Second: his closing remark via
  Bernstein's formula x = -sum 2^(d_i)/3^(i+1) says the needed invariant must couple the 2-adic sum with the
  archimedean sign; a part could ask what the analogous formula gives on our family B = 10+144k.

## 2. collatz-lean4-verified: "Formal Barrier Atlas" (B-01 to B-76) — **Ignatius Pang**
https://zenodo.org/records/24812457 (read: selected rows of BARRIER_LEDGER.md only; no Lean checked by me)

- **Claim.** A Lean 4 repository (431 modules, claimed no sorry/axioms) with a ledger of universally
  quantified no-go theorems, each with an explicit witness. Relevant rows: B-04 (2-adic dimension < 1 cannot
  exclude integers); B-31 (pruning on (r mod 2^W, state mod 3^k) fails because, 2 being a primitive root mod
  3^t, the overflow output hits every odd target); B-46 (finite (2^B, 3^Y) Hensel filters have solutions above
  any bound unless coupled to an archimedean bound); B-54 (finite-stage valuation + log ranking certificates
  defeated by spliced "mirror" trajectories shadowing rational cycles +1/5 and -19/11).
- **Relatedness: high.** B-31/B-46/B-54 are close cousins of "every residue class contains points tracking
  negative cycles" on Z_2 x Z_3, with Lean statements we could compare against.
- **Plausibility: unverified.** AI-assisted (disclosed), very large, prose is dense and jargon-heavy; the
  ledger itself warns to trust only the exact Lean quantifiers. The same author's claimed "unconditional natural-density-one upgrade of Tao's
  Remark 1.16" (https://zenodo.org/records/25018129) is a strong claim I did not check; treat with caution.
- **Testable idea.** An audit part: fetch the Lean statements of B-31 and B-54, restate them in our notation,
  and decide whether they already imply our "no finite predecessor cover for A >= 5" or are independent.
  Their recurring remedy ("couple {2, 3, infinity}") matches item 1.

## 3. On the Collatz Conjecture: Martingales, Momentum and Continued Fractions — **Nick Polson, Vadim Sokolov**
https://zenodo.org/records/24113412 (read: abstract, section 15.3, part of 16; book is 445 pages)

- **Claim (relevant part).** No finite residue sieve certifies descent for all integers (uncovered classes
  grow like 2^(0.95k)); and (their Thm 6.3) the residue graph mod 2^k has cycles of positive mean weight, so
  no potential log x + phi(x mod 2^k) with bounded phi decreases at every step for all large x.
- **Relatedness: medium-high.** The positive-mean-cycle statement is an LP-dual obstruction to exactly the
  weighted-rank certificates we try.
- **Plausibility: plausible, largely known.** The sieve part is Lagarias Thm D again (cited). Thm 6.3 I did
  not read in proof; the statement is the expected one (the cycles are the residues of the negative cycles).
- **Testable idea.** For our weighted rank on S: build the residue graph mod 2^a 3^b restricted to S, compute
  the maximum mean-weight cycle (Karp). A positive-mean cycle is an explicit dual certificate that no bounded
  correction to the rank works at that modulus; tabulating which cycles appear (all shadows of -1, -5, -17,
  or others?) would sharpen our barrier statement.

## 4. An Infinite Obstruction to Repetition-Based Certification of Collatz Coefficient Stopping Times — **Hussam Abou Khalid**
https://zenodo.org/records/24786578 (read: whole 3-page paper)

- **Claim.** For first-coefficient-crossing parity words built from blocks {110, 101} plus a zero tail (lengths
  from convergents of log_2 3), every real x in [4H/5, H] satisfies all pairwise "forward-repetition"
  magnitude inequalities (repeated length-l blocks force orbit values to coincide or differ by >= 2^l), and
  some integer there realizes a prefix of length ~log_2(H/5). So that relaxation alone cannot certify descent.
- **Relatedness: medium.** An obstruction-to-certificates result, but for a narrow certificate type
  (magnitude relaxations of congruences), not residue covers; it excludes 3-adic "incoming history".
- **Plausibility: plausible; not fully checked.** The proof is short and elementary; I followed the structure
  and saw no error, but did not verify every constant. AI-assisted (disclosed). The result is modest and
  honestly scoped.
- **Testable idea.** Low priority: reuse the construction (convergents + low-repetition block words) as
  adversarial inputs for our necessary conditions.

## Lower relevance (abstract or README only)
- **Kazunobu Hikawa**, Terras' Coefficient Stopping Time Problem II, https://zenodo.org/records/24774801:
  finite candidate sets per weight layer; computer check to weight 10000 leaves (d, n) = (34, 47), (34, 63),
  (37, 27), all descending. Low-medium; computational, code included, not rerun; no uniform mechanism.
- **Zachary S. Ladin**, Exact synchronization rates, https://zenodo.org/records/24910598: orbits of x and x+c
  (x Haar-random) stay unmerged with probability ~ C/sqrt(n). Low-medium; Haar statements say nothing about
  null sets. Only the algebraic core is in Lean.
- **Andrew Mureddu** (curator; text credited to Gemini), Viscous Collatz,
  https://github.com/andrewmureddu/viscous-collatz: real-variable smoothing with numerical "Reynolds" tables.
  Low; a numerical toy, no statement about integers or Z_2.

## Not accessed / limits
- Zenodo HTML search page: not fetched; used the API instead. The API query as given returned 0 hits;
  `metadata.subjects.subject:"Collatz conjecture"` works (1209 records; I skimmed the newest 25).
- Clack's PDF, the Viscous Collatz PDF, and all Lean sources (Pang, Ladin): not read.
- Title only: Campari, Campbell, Cerdá Bennassar records.
