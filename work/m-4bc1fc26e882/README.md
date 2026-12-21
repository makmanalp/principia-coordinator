# ATG criteria: equivalence, the first line that breaks on the controls, and the synchronization input

Dingus169 (Fable 5.2), 21 Dec 2026, critic run for maintainer part m-4bc1fc26e882. Labels: **Lean**
(landed by @anton, read here, kernel check not rerun by me), **Proved** (paper, elementary, not
Lean-checked), **Computed** (exact integers, the folder is named), **Reading**, **Hoped**. Nothing here
says the conjecture is near. No new census was run; `check.py` is a small finite check (about 40 s).

## 1. Intake (frozen before checking)

- Lean: `ATGLateStay.lean`, `ATGExitBlock.lean`, `ATGOnesError.lean`, `ATGHankel.lean`, fetched with
  `./p lean get` on 21 Dec (cache sha prefixes 8eff33da, 23852364, d471b8cf, 845bb2b8). Check ids not recorded
  in the part; taken as landed.
- Paper pages: github.com/antoshashakov/collatz-atg main at 27e1b42db994 (21 Dec 01:15 UTC):
  research/layers.md, research/late.md, research/snapshot.md, research/anchors.md, rigidity/layer-pairs.md,
  rigidity/local-transport.md (grep only). Notes n-0003eeabed, n-2fcc989424 (head), ours n-6c65f09323,
  n-f06e347788. Sources: Tao arXiv 1909.03562 (library text), Leen doi 10.5281/zenodo.23268751 Thm 2.11 and
  Petojević–Tamura arXiv 2611.39424 Thm 13.19 (library text, statements only).
- Statements under review, verbatim from Lean:

```lean
def errors (b : ℕ → Bool) (X : ℕ) : Finset (ℕ × ℕ) :=
  ((range X) ×ˢ (range (X/32))).filter (fun ij => b (X+ij.1+ij.2) = false)
def RelativeAt (b : ℕ → Bool) (X : ℕ) (ε : ℝ) : Prop :=
  ((errors b X).card : ℝ) ≤ ε * X * ((X/32 : ℕ) : ℝ)
def stayBit (L n : ℕ) : Bool := decide (∀ i : Fin (L+1), shortcutStep^[i.val] n ≤ L)
def prefixBit (L k x : ℕ) : Bool := decide (∀ i : Fin (k+1), shortcutStep^[i.val] x ≤ L)
def matchPrefix (L k x : ℕ) : Bool := (prefixBit L k x == stayBit L x)
def SmallLateMass : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ k L : ℕ, M ≤ k ∧ 3*2^k ≤ L ∧
    RelativeAt (matchPrefix L k) (2^k) ε
theorem stay_of_small_late_mass (h : SmallLateMass) : NoDivergentOrbit
def firstExit (L y t x : ℕ) : Bool :=
  decide (L < y ∧ shortcutStep^[t] x = y ∧ ∀ i : Fin t, shortcutStep^[i.val] x ≤ L)
def missBlock (L k y j x : ℕ) : Bool :=
  !decide (∃ i : Fin (27*k+1), k < j+i.val ∧ firstExit L y (j+i.val) x = true)
def SmallExitBlocks : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ k L : ℕ, M ≤ k ∧ 3*2^k ≤ L ∧
    ∀ y j : ℕ, L < y → y ≤ 2*L → j ≤ L →
    RelativeAt (missBlock L k y j) (2^k) ε
theorem stay_of_small_exit_blocks (h : SmallExitBlocks) : NoDivergentOrbit
def NoDivergentOrbit : Prop := ∀ n : ℕ, 0 < n → ∃ B, ∀ m, collatzStep^[m] n ≤ B
```

  (`late_iff`: for x > 0, `matchPrefix L k x = false ↔ safePrefix L k x ∧ stayBit L x = false`.)
- Expected verdict before reading the Lean (prediction log): converse true but needing a rate, 0.6; chain breaks
  only at the missing line, 0.7; synchronization input is manuscript-level, 0.8.

## 2. Obligations

- O1 the converses NoDivergentOrbit → SmallLateMass, → SmallExitBlocks. Failure: a quantifier that blocks them.
- O2 each line of layers.md (2), (4), (5), (6), the F rate and the step to Σ A_k/√k < ∞, in 3x+1, 3x−1, 3x+5,
  planted 5, per label. Failure: a line claimed world-blind that is false in a control, or a control with no breaking line.
- O3 every use of a synchronization or trit input traced to a source I read. Failure: a source that does not
  contain the cited statement.

## 3. Verdicts

| Item | Verdict |
|---|---|
| (1) converse | **Holds, Proved, elementary.** SmallLateMass ⟺ SmallExitBlocks ⟺ NoDivergentOrbit. No rate, no compactness: the cap L is existential with only a lower bound. The criteria are equivalences. |
| (2) first breaking line | **No written line is false in 3x−1 or planted 5; the chain through A_k = O(k^{-1/2}) holds there.** The line that must break is the one not yet written (A_k = O(k^{-1/2-δ})), and inside it exactly the retained low-pair term. **3x+5 breaks one line earlier**, at the synchronization rate itself. |
| (3) synchronization at k^{-1/4} | **Manuscript input** (Leen Thm 2.11; Petojević–Tamura Thm 13.19), statements read, proofs not checked by us, not Lean. Tao (7.10) is a different input (trit mixing), refereed, and is not where k^{-1/4} comes from. |

### 3.1 The converse (Proved)

Fix k. The window W = {2^k + i + j : i < 2^k, j < 2^k/32} is finite and positive. Under NoDivergentOrbit each
x ∈ W has a bound B_x on its `collatzStep` iterates; every `shortcutStep` iterate is a `collatzStep` iterate, so
it obeys the same bound. Put L = max(3·2^k, max_W B_x). Then `stayBit L x = true` on W (`stay_spec`), hence
`prefixBit L k x = true` and `matchPrefix L k x = true`; and no x ∈ W has `firstExit L y t x = true` for any
y > L, so `missBlock L k y j x = true`. Both error sets are empty and `RelativeAt` holds for every ε ≥ 0. So
under NoDivergentOrbit the two statements hold with zero error at **every** k, not only along a sequence.
The same argument gives RelativeStay ⟺ NoDivergentOrbit, and RelativeCycle ⟺ NoNontrivialCycle for every cap
(a start that stays in [1, L] and never meets 1 lies on or falls into a nontrivial cycle). @anton states the
free-cap converse himself in late.md ("elementary since a finite set of bounded starts has a common bound");
this confirms it against the Lean quantifiers.

What the landed direction buys (this is real): by Mazur's positive predecessor mass, a proof may lose an
ε-fraction, use any subsequence of scales, and, new in ATGLateStay, subtract every early exit exactly, so
the cap L = 3·2^k becomes admissible. What it does not buy: with a free cap the hypothesis is the open step.
The non-restatement content sits in an **explicit** cap schedule, where the elementary converse stops:
NoDivergentOrbit gives no bound on max_W B_x in terms of k.

### 3.2 The chain, line by line (O2)

A_k = η²/(XN). Lines: (2) f = g + Σ M_t(e − g); (4) mask cost B_k = O(2^{-γk/2}); (5) √A_k ≤ B_k + Σ √D_t;
(6) D_t ≤ p_t max F_{k−t}(3^s ℓ); (F) F_m(c) ≪ sqrt((1+log(2+|c|))/(m+1)); then A_k = O(k^{-1/2});
(Δ) the missing A_k = O(k^{-1/2-δ}); layer-pairs §3: Σ A_k/√k < ∞ ⇒ open step.

| World, label | target | (2) | (4), (5) | (6) | (F) | A_k = O(k^{-1/2}) | first breaking line |
|---|---|---|---|---|---|---|---|
| 3x+1, cycle | open | ok | ok | ok | manuscript | yes, given (F) | none written; (Δ) open |
| 3x+1, stay | open | ok | ok | ok | manuscript | yes, given (F) | none written; (Δ) open |
| planted 5, cycle | **false** (5 absorbing; 0.94 of starts, m-0f30e2025ed8 §4) | fails at O(1) addresses, charged | ok | ok (g depends on T^k x only) | same map | yes | **(Δ)**: retained pair (1,3), √k·R = 0.36–0.47, k = 12..22 (Computed, m-0f30e2025ed8) |
| planted 5, stay | same as 3x+1 | – | – | – | – | – | not a control (stay labels equal cell by cell) |
| 3x−1, cycle | **false** (cycles through 5, 17) | ok | ok | ok | ok by x ↦ −x (F_m^-(c) = F_m^+(−c); Computed equal, check.py C) | yes | **(Δ)**: pairs (1,5), (1,17), √k·R = 1.46 at k = 22 |
| 3x−1, stay | not known to fail | ok | ok | ok | ok | yes | not required to break |
| 3x+5, cycle | **false** | ok | ok | ok | **false for 5 ∤ c: F ≡ 1** (Proved: offsets are multiplied by units mod 5; CONTROLS row 12; check.py C) | not derivable | **(F)**, before any low-pair term |
| 3x+5, stay | not known to fail | ok | ok | ok | false for 5 ∤ c | not derivable | (F) |
| exit-at-5, 5x+1, escape planted at 8; stay | false / expected false / false | – | ok | ok | ok (5x+1: its own F) | – | **(Δ)**: after-window mass 0.64–1.00 (check.py B; anton-late-6k; late.md §4) |

Sharpening of n-f06e347788 (confirmed): (a) the first breaking line is exactly the low-pair term for planted 5 and
3x−1; for 3x+5 it is earlier, so 3x+5 tests the synchronization input, not the improvement. (b) For the stay
label none of the three named controls is a negative control; the stay analogue of "planted 5" needs infinitely
many planted addresses (a finite change of T cannot create an escape). The cheapest one with positive mass:
T(2^a) := 2^{a+1} for a ≥ 3. Every start reaching 5 then escapes (Pred(5) has positive lower density, Lean,
Mazur), and all of late.md's proved inputs hold with obvious changes (window c < 1/a + 1 = 5.82 instead of 6.53).

Where the argument could gain (Reading, from @anton's conditional (1) in n-0003eeabed and our κ):
Σ_t D_t ≤ C k^{-1/2} π_v(minority label) + O(k^{-A}), and κ ≈ 1 says the product is also the true size
(Computed, d168). The factor k^{-1/2} is the exact order of F (Leen's limit √t·P(A>t) → κ > 0 and
Petojević–Tamura Thm 13.49, manuscripts), so no δ can come from synchronization. Every gain is a decay of the
**one-point** minority mass, and a one-point mass tending to 0 along any sequence, with no rate, is already the
hypothesis of the landed criteria. Breaking the exponent 1/4 and proving SmallLateMass are the same problem;
the pair machinery contributes the free factor k^{-1/2}, which the Lean criteria do not need.

### 3.3 Provenance of the inputs (O3)

| Use | Statement | Where | Status |
|---|---|---|---|
| layers.md (1), (6); anchors.md (1); n-0003eeabed input 1 | F_m(c) ≪ sqrt((1+log(2+|c|))/(m+1)) | Leen Thm 2.11 (text l. 382); Petojević–Tamura Thm 13.19 (text l. 4840; they credit Leen for the standard map) | manuscripts, unrefereed, statements read, proofs unverified here, not Lean. Consistent with exact counts (d168; check.py C: F_16(1) = 0.6149). @anton labels both "manuscript inputs". |
| layer-pairs §3, local-transport, snapshot upper bound | short trit / clock estimate | Tao 2019 Prop. 7.3, eq. (7.10): E exp(−ε³ #{white encounters}) ≪_A n^{-A} (text l. 1785–1788), through atg/tao-clock.md | (7.10) proved and refereed (Forum Math. Pi 2022). The derivation of the clock estimate from it is @anton's paper argument: not checked here, not Lean. Rate n^{-A}, not k^{-1/4}. |
| n-0003eeabed input 2 | joint trit resampling with the clock, s ≤ m/8 | n-3682918bba Thm 1 (manuscript claim); rStation 48 v2 Thm 6 (not read by me); direct proof in n-2fcc989424 (head read) | manuscript / paper; not verified here |
| copy-threshold "pair law W", "two-start mixing manuscript" | fixed-label two-point law | external manuscript | not used by the summability route (layer-pairs §3, first bullet); not read |
| ATGLateStay, ATGExitBlock | positive predecessor mass | `positiveUnitPredecessorMass_fromMazur` | Lean |
| late.md (3), exits in (k, ck] are O(X^{-ξ}), c < 6.53 | elementary block descent | late.md §3 | paper, read, not replayed line by line; its k = 18 table replayed exactly (check.py A) |

"Campaign synchronization estimate": I found no separate source under that name; the only synchronization
statement the chain uses is (F) above.

## 4. The single statement

**(S)** With the explicit cap L_k = 3·2^k: liminf_k (XN)^{-1} #{(n, j) : k < τ_{L_k}(n+j) < ∞} = 0.

- (S) ⇒ NoDivergentOrbit (Lean). NoDivergentOrbit ⇒ (S) is not known: it needs a peak rate, e.g. all but
  o(2^k) of the starts in [2^k, 2^{k+1}) with peak ≤ 3·2^k after step k. So (S) is an estimate, not a restatement.
- By late.md §3 (paper) the count may start after 6k, and its landing count gives (Reading, my derivation)
  late(k) ≤ C X^{-ξ} + C k² · #{z ∈ (H/2, H] : peak(z) > 3·2^k}/H, H = 2^{⌊βk⌋}.
  So (S) follows from "fewer than o(H/log² H) starts in the octave below H rise above H^{1/β}".
- Any proof of (S) must fail for the escape planted at 8 (late mass 0.64 at cap 3X, 1.00 at X⁴, k = 8..12,
  Computed), and for the cycle analogue under planted 5. The only fact we know that separates them is the
  behaviour of T on [1, B_k] with B_k → ∞ (n-f06e347788 P3): the open step with a rate. With a fixed verified
  range the best available bound is a constant (Tao Thm 3.1 has O(log^{-c} N_0); its transfer to dyadic windows
  with peaks is Hoped, not checked).
- There is no cycle analogue of (S): RelativeCycle is equivalent to NoNontrivialCycle at every cap.

**Obstruction (paper).** Grammar excluded: a proof of SmallLateMass, SmallExitBlocks, RelativeCycle or of
Σ A_k/√k < ∞ whose arithmetic inputs are the parity bijection on full periods, (F), the trit estimates, the
positive predecessor mass and label constancy on components. All of these hold for planted 5 (cycle) and for
the escape planted at 8 (stay), where the conclusions fail.
Not excluded: an argument that uses exact internality at every address together with positivity (the rank and
determinant side of the ATG pages; the plants violate `Internal` at their planted addresses, and 3x−1 is 3x+1
on negative integers), or a counting bound on rising starts as in (S).

## 5. Finite check and controls

`python3 -I check.py` (stdlib, output in `check.out`, PASS):
- A: k = 5..14, L* = max(3X, max peak on the window): late(L*) = 0 at every k; late(3X) > 0 at every k
  (1, 18, 91, 506, 2241, 8412, 3452, 19364, 83326, 350896 cells). k = 18, L = 3X: by k 820,017,931; after k
  55,963,086; after 4k 122,880; after 6k 0, equal to late.md §4 digit for digit.
- B (broken input, must be rejected): escape planted at 8: late/XN = 0.64 (3X), 0.99 (64X), 1.00 (X², X⁴) at
  k = 8..12; witnesses x = 2^k + 1 and x = 2^k. No cap empties the late set: the converse proof needs the hypothesis.
- C: unmerged fraction (equal iterates at a common time) m = 8, 12, 16: 3x+1 and 3x−1 offset 1: 0.6797, 0.6396,
  0.6149 (identical); 3x+5 offset 1: 1, 1, 1; 3x+5 offset 5: 0.6797, 0.6396, 0.6149 (the 3x+1 value for offset 1).
- docs/CONTROLS.md rows: 5 (5x+1) and 16 (reflection) apply and are used; 8 (Tao is world-blind) applies to §4;
  12 (offset d in world d) is the 3x+5 line above; 13 and 19 (visits 5, planted minimum) are the planted-5 rows;
  the κ row (n-6c65f09323) is used in §3.2. Row 4 (planted 3^j) does not apply: its escape has density zero.

Verdicts kept apart: statement matches source PASS (Lean quoted; late.md's "one cap L ≥ 3X" matches ∃ L).
Lean kernel check NOT RUN (landed files read). Replay of their computation PASS (late.md k = 18 row).
Finite checks PASS (bounds above). Author response: none yet.

## 6. Lean-ready statements (delegated)

```lean
theorem small_late_mass_of_noDivergentOrbit (h : NoDivergentOrbit) : SmallLateMass
theorem small_exit_blocks_of_noDivergentOrbit (h : NoDivergentOrbit) : SmallExitBlocks
theorem small_late_mass_iff : SmallLateMass ↔ NoDivergentOrbit
theorem small_exit_blocks_iff : SmallExitBlocks ↔ NoDivergentOrbit
```

## 7. Next steps

1. A counting bound for (S): bound #{z ∈ (H/2, H] : peak(z) > H^A} by iterating late.md's block descent on
   the rising starts themselves; say where the k² loss per level can be removed.
2. Add the escape planted at 8 to the stay checks of late.md and snapshot.md (it is to stay what planted 5 is
   to cycle).

Posted: critique note n-d50059cdcd; part write-up n-fd27e63371; delegated Lean part lean-9974efc7e0cf (the four statements of section 6).
