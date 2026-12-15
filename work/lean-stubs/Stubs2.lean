import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.MixedResiduesMore

/-!
# Literature statement stubs, batch 2 (backlog #227 scale-up)

STATEMENT FILE. Each theorem restates a published (or clearly labelled unrefereed 2026)
result against the project's definitions (`collatzStep`, `shortcutStep`, `ReachesOne`,
`reachesTarget`, `positiveStartsFraction`) and is closed with `sorry`. Nothing here is
proved or to be landed; a `sorry` here is a citation, not a claim. Faithfulness notes and
card ids are in `STUBS.md`; card id → stub name in `stub_map.tsv`.

The prelude repeats the pilot's `parityWord` / `blockWord` verbatim (this file is
standalone; drop the copies if the two files are ever merged). Every other local notion
gets a proved non-vacuity control (`decide` / `norm_num`) at the end of the file.
-/

namespace CollatzConjecture.LitStubs

open Finset Filter Function

/-! ## Prelude (copied from the pilot `Stubs.lean`) -/

/-- The first `L` parities of the shortcut orbit of `x` (`true` = odd). -/
def parityWord (x L : ℕ) : List Bool :=
  (List.range L).map fun i => !decide (Even (shortcutStep^[i] x))

/-- The parity word `1^{k₁} 0^{l₁} … 1^{k_m} 0^{l_m}` of an `m`-cycle with run lengths `ks`, `ls`. -/
def blockWord (ks ls : List ℕ) : List Bool :=
  (List.zipWith (fun k l => List.replicate k true ++ List.replicate l false) ks ls).flatten

/-! ## New local notions -/

/-- Strip factors of two, with fuel (so `decide` can evaluate it). -/
def oddPartAux : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n % 2 = 0 ∧ 0 < n then oddPartAux f (n / 2) else n

/-- Odd part of `n` (fuel `n` suffices). -/
def oddPart (n : ℕ) : ℕ := oddPartAux n n

/-- Brox's `T₁` / Sander's `C`: the odd-to-odd (Syracuse) map `x ↦ (3x+1)/2^{v₂(3x+1)}`. -/
def syracuse (x : ℕ) : ℕ := oddPart (3 * x + 1)

/-- Brox's δ: number of descending elements (`k(x) ≥ 2`, i.e. `4 ∣ 3x+1`) among the first `p`
Syracuse iterates of `x`. -/
def descents (x p : ℕ) : ℕ :=
  ((List.range p).filter fun i => (3 * syracuse^[i] x + 1) % 4 == 0).length

/-- Number of odd terms among `x, T x, …, T^{j-1} x` (shortcut map). -/
def oddCount (x j : ℕ) : ℕ := (parityWord x j).count true

/-- Bernstein–Lagarias `Q_n = Φ_n⁻¹` on `[0, 2^n)`: `x ↦ ∑_{j<n} (T^j x mod 2) 2^j`. -/
def parityVec (n x : ℕ) : ℕ :=
  ((List.range n).map fun j => (shortcutStep^[j] x % 2) * 2 ^ j).sum

/-- Rozier–Terracol Definition 1.1: `n, T n, …, T^j n` is paradoxical (`n > 2`, `j ≥ 1`,
`3^q < 2^j` with `q` odd terms among the first `j`, and `T^j n ≥ n`). -/
abbrev paradoxical (n j : ℕ) : Prop :=
  2 < n ∧ 0 < j ∧ 3 ^ oddCount n j < 2 ^ j ∧ n ≤ shortcutStep^[j] n

/-- Number of halvings among the first `k` steps of the ordinary map from `n`. -/
def halvingCount (n k : ℕ) : ℕ :=
  ((List.range k).filter fun i => collatzStep^[i] n % 2 == 0).length

/-- Gao (Said Duran Definition 1.1): `n` and `n+1` coalesce at step `k`. -/
abbrev gaoCoalesceAt (n k : ℕ) : Prop :=
  collatzStep^[k] n = collatzStep^[k] (n + 1) ∧ halvingCount n k = halvingCount (n + 1) k ∧
    ∀ i ≤ k, collatzStep^[i] n ≠ 1 ∧ collatzStep^[i] (n + 1) ≠ 1

/-- Lagarias–Soundararajan Definition 2.1, as a bound: the discrepancy of `y₀,…,y_{N-1}` mod 1
is at most `ε` (`sup_{0≤α≤β≤1} |Z(α,β) − (β−α)| ≤ ε`). -/
def discrepancyAtMost {N : ℕ} (y : Fin N → ℝ) (ε : ℝ) : Prop := by
  classical
  exact ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
    |(((univ.filter fun i => α ≤ Int.fract (y i) ∧ Int.fract (y i) ≤ β).card : ℝ) / N) -
      (β - α)| ≤ ε

/-- Thomas `c_i(n)`: number of distinct orbit elements `≡ i (mod 18)`, for an `n` with
`collatzStep^[k] n = 1` (then the orbit is `{C^j n : j < k + 3}`). -/
def orbitClassCount (n k i : ℕ) : ℕ :=
  (((range (k + 3)).image fun j => collatzStep^[j] n).filter fun m => m % 18 = i).card

/-! ## Cycles -/

/-- **Brox 2000, Theorem 1.1** (positive-integer cycles): only finitely many Collatz cycles
`Γ` (cycles of the odd-to-odd map `T₁`) satisfy `δ(Γ) < 2 log |Γ|`. Stated as finiteness of
the set of their elements. T. Brox, *Collatz cycles with few descents*, Acta Arith. 92 (2000)
181–188, DOI 10.4064/aa-92-2-181-188. Card `W898122667#Thm 1.1`. -/
theorem brox2000_few_descents_finite :
    Set.Finite {x : ℕ | Odd x ∧ ∃ p, 0 < p ∧ syracuse^[p] x = x ∧
      (∀ j, 0 < j → j < p → syracuse^[j] x ≠ x) ∧ (descents x p : ℝ) < 2 * Real.log p} :=
  sorry

/-- **Brox 2000, Corollary 1.2** (positive-integer cycles): for each `ν ≥ 1` only finitely
many Collatz cycles have `δ(Γ) ≤ ν`. DOI 10.4064/aa-92-2-181-188. (Not carded separately;
card `W898122667#Thm 1.1`.) -/
theorem brox2000_bounded_descents_finite (ν : ℕ) (hν : 1 ≤ ν) :
    Set.Finite {x : ℕ | Odd x ∧ ∃ p, 0 < p ∧ syracuse^[p] x = x ∧
      (∀ j, 0 < j → j < p → syracuse^[j] x ≠ x) ∧ descents x p ≤ ν} :=
  sorry

/-- **Simons–de Weger 2005, Theorem 3(a)** (credited to Brox): for each `m ≥ 1` there are
only finitely many `m`-cycles; stated as finiteness of the set of odd-run starts `x` whose
first `∑kᵢ+∑lᵢ` shortcut parities are `1^{k₁}0^{l₁}…1^{k_m}0^{l_m}` and which return.
Acta Arith. 117 (2005) 51–70, DOI 10.4064/aa117-1-3. Card `W2117023484#Thm 3(a)`. -/
theorem simonsDeWeger2005_finitely_many_m_cycles (m : ℕ) (hm : 1 ≤ m) :
    Set.Finite {x : ℕ | 0 < x ∧ ∃ ks ls : List ℕ, ks.length = m ∧ ls.length = m ∧
      (∀ k ∈ ks, 0 < k) ∧ (∀ l ∈ ls, 0 < l) ∧
      parityWord x (ks.sum + ls.sum) = blockWord ks ls ∧
      shortcutStep^[ks.sum + ls.sum] x = x} :=
  sorry

/-- **Simons–de Weger 2005, Theorem 3(c)**: for `69 ≤ m ≤ 72` every nontrivial `m`-cycle has
`x_min > 3.3889·10¹⁷`. DOI 10.4064/aa117-1-3. Card `W2117023484#Thm 3(c)`. -/
theorem simonsDeWeger2005_m69_72_xmin (x : ℕ) (ks ls : List ℕ)
    (hlen : ks.length = ls.length) (hm : 69 ≤ ks.length) (hm72 : ks.length ≤ 72)
    (hk : ∀ k ∈ ks, 0 < k) (hl : ∀ l ∈ ls, 0 < l) (hx : 0 < x) (hx1 : x ≠ 1)
    (hword : parityWord x (ks.sum + ls.sum) = blockWord ks ls)
    (hcyc : shortcutStep^[ks.sum + ls.sum] x = x) :
    ∀ i, 338890000000000000 < shortcutStep^[i] x :=
  sorry

/-- **Simons–de Weger 2005, Theorem 3(d), first bullet (lower bounds only)**: for
`73 ≤ m ≤ 90` a nontrivial `m`-cycle has `x_min > 3.3889·10¹⁷` and `K > 5.2673·10¹⁵`
odd terms. DOI 10.4064/aa117-1-3. (Not carded separately; card `W2117023484#Thm 3(c)`.) -/
theorem simonsDeWeger2005_m73_90_lower_bounds (x : ℕ) (ks ls : List ℕ)
    (hlen : ks.length = ls.length) (hm : 73 ≤ ks.length) (hm90 : ks.length ≤ 90)
    (hk : ∀ k ∈ ks, 0 < k) (hl : ∀ l ∈ ls, 0 < l) (hx : 0 < x) (hx1 : x ≠ 1)
    (hword : parityWord x (ks.sum + ls.sum) = blockWord ks ls)
    (hcyc : shortcutStep^[ks.sum + ls.sum] x = x) :
    5267300000000000 < ks.sum ∧ ∀ i, 338890000000000000 < shortcutStep^[i] x :=
  sorry

/-- **Gu 2026, Theorem 1.1** (UNREFEREED Zenodo preprint): every cycle of `T` on the positive
integers other than `(1,2)` has at least 170 local minima in its least period; stated as: no
`m`-cycle word with `m ≤ 169` other than at `x = 1`. Q. Gu, *Nontrivial Collatz cycles have at
least 170 local minima*, Zenodo (2026), DOI 10.5281/zenodo.25225225.
Card `doi:10.5281/zenodo.25225225#Thm 1.1`. -/
theorem gu2026_no_m_cycles_le_169 (x : ℕ) (ks ls : List ℕ)
    (hlen : ks.length = ls.length) (hm : 1 ≤ ks.length) (hm169 : ks.length ≤ 169)
    (hk : ∀ k ∈ ks, 0 < k) (hl : ∀ l ∈ ls, 0 < l) (hx : 0 < x)
    (hword : parityWord x (ks.sum + ls.sum) = blockWord ks ls)
    (hcyc : shortcutStep^[ks.sum + ls.sum] x = x) : x = 1 :=
  sorry

/-! ## Predecessor counts -/

open Classical in
/-- **Wirsching 1993, Theorem 3**: for every integer `a > 0` with `3 ∤ a`,
`ϑ_a(x) = #{n ∈ P(a) : n ≤ a x} ≥ x^0.48` for large `x` (integer `x` here).
G. Wirsching, *An improved estimate concerning 3n+1 predecessor sets*, Acta Arith. 63 (1993)
205–210, DOI 10.4064/aa-63-3-205-210. Card `W1012432664#Thm 3`. -/
theorem wirsching1993_predecessors_048 (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ (0.48 : ℝ) ≤ (((Icc 1 (a * x)).filter (reachesTarget a)).card : ℝ) :=
  sorry

open Classical in
/-- **Allikvere 2026, Theorem 1.1** (UNREFEREED Zenodo certificate preprint): for each positive
`a ≢ 0 (mod 3)`, `π_a(x) ≥ x^0.9145` for all sufficiently large `x`.
J. Allikvere, *An improved lower bound for the 3x+1 problem: π_a(x) ≥ x^0.9145*, Zenodo (2026)
(OpenAlex W7172098832). Card `W7172098832#Thm 1.1`. -/
theorem allikvere2026_pi_a_09145 (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ (0.9145 : ℝ) ≤ (((Icc 1 x).filter (reachesTarget a)).card : ℝ) :=
  sorry

/-- **Sander 1990, Theorem 1**: if for some `m ≥ 1` every odd `b ≡ (2^{2m}−1)/3 (mod 2^{2m−1})`
reaches 1, then every odd positive `b` reaches 1.
J. W. Sander, *On the (3N+1)-conjecture*, Acta Arith. 55 (1990) 241–248,
DOI 10.4064/aa-55-3-241-248. Card `W949302095#Thm 1`. -/
theorem sander1990_thin_class (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ b, 0 < b → Odd b →
      b % 2 ^ (2 * m - 1) = ((2 ^ (2 * m) - 1) / 3) % 2 ^ (2 * m - 1) → ReachesOne b) :
    ∀ b, 0 < b → Odd b → ReachesOne b :=
  sorry

open Classical in
/-- **Sander 1990, Theorem 2**: there is `x₀` with `#{b < x : b odd, b reaches 1} > x^{3/10}`
for `x > x₀`. DOI 10.4064/aa-55-3-241-248. Card `W949302095#Thm 2`. -/
theorem sander1990_descending_count :
    ∃ x₀ : ℕ, ∀ x > x₀,
      (x : ℝ) ^ ((3 : ℝ) / 10) < (((range x).filter fun b => Odd b ∧ ReachesOne b).card : ℝ) :=
  sorry

/-- **Redero 2026, Corollary 2.2** (UNREFEREED Zenodo preprint): if every odd multiple of 3
reaches 1, then every positive integer reaches 1.
J. Redero, *Réduction analytique et certification compacte L = 7 du problème de Collatz*,
Zenodo (2026) (OpenAlex W7160936283). Card `W7160936283#Cor 2.2`. -/
theorem redero2026_odd_multiples_of_three
    (h : ∀ x, Odd x → 3 ∣ x → ReachesOne x) : ∀ n, 0 < n → ReachesOne n :=
  sorry

/-! ## Stopping times and parity vectors -/

/-- **Applegate–Lagarias 2002, Theorem 1.1**: infinitely many `n ≥ 1` have a convergent
trajectory with total stopping time `σ_∞(n) ≥ (29 / (29 log 2 − 14 log 3)) log n ≈ 6.14316 log n`
(`σ_∞` = least `k` with `T^k n = 1`, shortcut map).
D. Applegate, J. C. Lagarias, *Lower bounds for the total stopping time of 3x+1 iterates*,
Math. Comp. 72 (2003) 1035–1049, DOI 10.1090/S0025-5718-02-01425-4 (arXiv math/0103054).
Card `ax:math/0103054` (no card yet; text local). -/
theorem applegateLagarias2003_total_stopping_time (N : ℕ) :
    ∃ n > N, ∃ k, shortcutStep^[k] n = 1 ∧ (∀ j < k, shortcutStep^[j] n ≠ 1) ∧
      29 / (29 * Real.log 2 - 14 * Real.log 3) * Real.log n ≤ k :=
  sorry

/-- **Terras 1976, Theorem 1.2 (Periodicity)**: two positive integers have the same length-`k`
parity (encoding) vector iff they are congruent mod `2^k`.
R. Terras, Acta Arith. 30 (1976) 241–252, DOI 10.4064/aa-30-3-241-252.
Card `W2151214850#Thm 1.2 (periodicity)`. -/
theorem terras1976_periodicity (n m k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    parityWord n k = parityWord m k ↔ Nat.ModEq (2 ^ k) n m :=
  sorry

open Classical in
/-- **Terras 1976, Theorem 1.11**: for each `l ≥ 1` the density of `{n : χ(n) ≥ l}` (stopping
time at least `l`, i.e. `T^k n ≥ n` for `1 ≤ k < l`) exists and equals `P[τ ≥ l]`
`= 2^{-l} #{n ∈ [1, 2^l] : 3^{S_i(n)} > 2^i for 1 ≤ i ≤ l−1}` (Terras (6)).
DOI 10.4064/aa-30-3-241-252. Card `W2151214850#Thm 1.11`. -/
theorem terras1976_stopping_time_density (l : ℕ) (hl : 1 ≤ l) :
    Tendsto (positiveStartsFraction fun n => ∀ k, 1 ≤ k → k < l → n ≤ shortcutStep^[k] n)
      atTop (nhds ((((Icc 1 (2 ^ l)).filter fun n =>
        ∀ i, 1 ≤ i → i < l → 2 ^ i < 3 ^ oddCount n i).card : ℝ) / 2 ^ l)) :=
  sorry

/-- **Lagarias 1990, Corollary 2.1b** (positive-integer case): a divergent trajectory has an
aperiodic parity sequence. J. C. Lagarias, *The set of rational cycles for the 3x+1 problem*,
Acta Arith. 56 (1990) 33–53, DOI 10.4064/aa-56-1-33-53. Card `W328102545#Cor 2.1b`. -/
theorem lagarias1990_divergent_aperiodic (x : ℕ)
    (hdiv : Tendsto (fun k => shortcutStep^[k] x) atTop atTop) :
    ¬ ∃ p N, 0 < p ∧ ∀ i ≥ N, shortcutStep^[i + p] x % 2 = shortcutStep^[i] x % 2 :=
  sorry

/-- **Bernstein–Lagarias 1996, Corollary 3.1A**: the permutation `Φ_n` of `ℤ/2ⁿ` induced by the
3x+1 conjugacy map has order `2^{n−4}` for `n ≥ 6`; stated for `Q_n = Φ_n⁻¹ = parityVec n`
(same order): `Q_n^{2^{n−4}} = id` on `[0,2ⁿ)` and `Q_n^{2^{n−5}} ≠ id`.
D. J. Bernstein, J. C. Lagarias, *The 3x+1 conjugacy map*, Canad. J. Math. 48 (1996)
1154–1169, DOI 10.4153/CJM-1996-060-x. Card `W2033304944#Cor 3.1A`. -/
theorem bernsteinLagarias1996_conjugacy_order (n : ℕ) (hn : 6 ≤ n) :
    (∀ x < 2 ^ n, (parityVec n)^[2 ^ (n - 4)] x = x) ∧
      ∃ x < 2 ^ n, (parityVec n)^[2 ^ (n - 5)] x ≠ x :=
  sorry

/-! ## Paradoxical sequences (Rozier–Terracol) -/

/-- **Rozier–Terracol 2026, Theorem 1.3** (computational): exactly 593 paradoxical sequences
start at `n ≤ 4614`; any other starts above `2.8·10¹⁹`; if there are no others, the Collatz
conjecture holds. O. Rozier, C. Terracol, *Paradoxical behavior in Collatz sequences*
(arXiv 2502.00948; card marks it unrefereed). Card `W4407126897#Thm 1.3`. -/
theorem rozierTerracol2026_paradoxical_count :
    Set.ncard {p : ℕ × ℕ | p.1 ≤ 4614 ∧ paradoxical p.1 p.2} = 593 ∧
      (∀ n j, paradoxical n j → n ≤ 4614 ∨ 28000000000000000000 < n) ∧
      ((∀ n j, paradoxical n j → n ≤ 4614) → ∀ n, 0 < n → ReachesOne n) :=
  sorry

/-- **Rozier–Terracol 2026, Theorem 3.2**: if `n ≥ 2` has infinite stopping time, infinitely many
paradoxical sequences start at integers `2^k n`. arXiv 2502.00948. Card `W4407126897#Thm 3.2`. -/
theorem rozierTerracol2026_infinite_stopping (n : ℕ) (hn : 2 ≤ n)
    (hinf : ∀ j, 1 ≤ j → n ≤ shortcutStep^[j] n) :
    Set.Infinite {p : ℕ × ℕ | (∃ k, p.1 = 2 ^ k * n) ∧ paradoxical p.1 p.2} :=
  sorry

/-- **Rozier–Terracol 2026, Corollary 3.3**: if there are only finitely many paradoxical
sequences, the Collatz conjecture is true. arXiv 2502.00948. (Card `W4407126897#Thm 3.2`.) -/
theorem rozierTerracol2026_finite_paradoxical_imp_collatz
    (hfin : Set.Finite {p : ℕ × ℕ | paradoxical p.1 p.2}) : ∀ n, 0 < n → ReachesOne n :=
  sorry

/-! ## Density statements -/

open Classical in
/-- **Thomas 2017, Theorem 1**: let `W` be the set of `n` whose orbit reaches 1 and whose orbit
is nearly balanced over the six classes `I = {1,5,7,11,13,17} mod 18`
(`c_i(n) / ∑_{i∈I} c_i(n) ≤ 1/6 + 0.0215` for all `i ∈ I`). Then `#W ∩ [1,N] ≤ N^0.9999` for
large `N`. A. Thomas, *A non-uniform distribution property of most orbits, in case the 3x+1
conjecture is true*, Acta Arith. 178 (2017) 125–134, DOI 10.4064/aa8341-11-2016
(arXiv 1512.05852). Card `W2308211480#Thm 1`. -/
theorem thomas2017_nonuniform_mod18 :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((Icc 1 N).filter fun n => ∃ k, collatzStep^[k] n = 1 ∧
        ∀ i ∈ ({1, 5, 7, 11, 13, 17} : Finset ℕ),
          (orbitClassCount n k i : ℝ) ≤ (1 / 6 + 0.0215) *
            ∑ i' ∈ ({1, 5, 7, 11, 13, 17} : Finset ℕ), (orbitClassCount n k i' : ℝ)).card : ℝ) ≤
        (N : ℝ) ^ (0.9999 : ℝ) :=
  sorry

open Classical in
/-- **Lagarias–Soundararajan 2006, Theorem 2.1**: for every integer base `B ≥ 2` there is
`c(B) > 0` such that for all `N ≥ 1`, `X ≥ 2^N`, all but at most `c(B) N^{-1/36} X` seeds
`1 ≤ x₀ ≤ X` have `D({log_B T^k(x₀) : 1 ≤ k ≤ N}) ≤ 2 N^{-1/36}`.
J. C. Lagarias, K. Soundararajan, *Benford's law for the 3x+1 function*, J. London Math. Soc.
74 (2006) 289–303, DOI 10.1112/S0024610706023131. Card `W2110835021#Thm 2.1`. -/
theorem lagariasSoundararajan2006_benford (B : ℕ) (hB : 2 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ N X : ℕ, 1 ≤ N → 2 ^ N ≤ X →
      (((Icc 1 X).filter fun x₀ => ¬ discrepancyAtMost
          (fun k : Fin N => Real.logb B (shortcutStep^[k.val + 1] x₀))
          (2 * (N : ℝ) ^ (-(1 : ℝ) / 36))).card : ℝ) ≤ c * (N : ℝ) ^ (-(1 : ℝ) / 36) * X :=
  sorry

/-- **Said Duran 2026, Theorem 4.1 = Theorem A** (UNREFEREED Zenodo preprint, Lean-verified by
the author): `G = {n : C^k(n) = C^k(n+1) for some k ≤ log₂ n}` has natural density one
(`k ≤ log₂ n` written `2^k ≤ n`). O. J. Said Duran, *Consecutive integers coalesce with density
one under the Collatz map*, Zenodo (2026) (OpenAlex W7214676410). Card
`W7214676410#Thm 4.1 (Gao's conjecture)`. -/
theorem saidDuran2026_gao_density_one :
    Tendsto (positiveStartsFraction fun n =>
      ∃ k, 2 ^ k ≤ n ∧ collatzStep^[k] n = collatzStep^[k] (n + 1)) atTop (nhds 1) :=
  sorry

open Classical in
/-- **Said Duran 2026, Theorem B** (Gao's form; UNREFEREED): `d̄_k = 2^{-k} #{0 ≤ n < 2^k − 1 :
n, n+1 coalesce at a step j ≤ k} → 1` and `d(x) = x⁻¹ #{0 ≤ n < x : n, n+1 coalesce} → 1`.
Zenodo (2026) (OpenAlex W7214676410). (Card `W7214676410#Thm 4.1 (Gao's conjecture)`.) -/
theorem saidDuran2026_gao_form :
    Tendsto (fun k : ℕ => (((range (2 ^ k - 1)).filter fun n => ∃ j ≤ k, gaoCoalesceAt n j).card
      : ℝ) / 2 ^ k) atTop (nhds 1) ∧
    Tendsto (fun x : ℕ => (((range x).filter fun n => ∃ j, gaoCoalesceAt n j).card : ℝ) / x)
      atTop (nhds 1) :=
  sorry

/-! ## Non-vacuity controls (proved, no sorry) -/

/-- `syracuse` and `descents` compute what Brox's `T₁` and `δ` should: `T₁(1) = 1` (descending),
`T₁(7) = 11`, `T₁(5) = 1`, `T₁(3) = 5`. -/
theorem syracuse_control :
    syracuse 1 = 1 ∧ syracuse 7 = 11 ∧ syracuse 5 = 1 ∧ syracuse 3 = 5 ∧ descents 1 1 = 1 ∧
      descents 7 2 = 0 := by
  decide

/-- The trivial cycle meets the block-word hypotheses with `m = 1` (pilot control, repeated). -/
theorem trivial_cycle_meets_block_hyps :
    parityWord 1 ([1].sum + [1].sum) = blockWord [1] [1] ∧
      shortcutStep^[[1].sum + [1].sum] 1 = 1 := by
  decide

/-- `oddCount`: 7 → 11 → 17 → 26 → 13 → 20 → 10 → 5 has 5 odd terms among the first 8;
`(7, 8)` is paradoxical (`3^5 = 243 < 256`, `T^8 7 = 8 ≥ 7`). -/
theorem paradoxical_control : oddCount 7 8 = 5 ∧ paradoxical 7 8 := by
  decide

/-- Bernstein–Lagarias at `n = 6`: `Q_6^4 = id` on `[0, 64)` and `Q_6^2 5 ≠ 5`, so `Q_6` has
order exactly `4 = 2^{6−4}` (also checked numerically for `n ≤ 10`). -/
theorem conjugacy_order_six :
    (∀ x < 2 ^ 6, (parityVec 6)^[2 ^ (6 - 4)] x = x) ∧ (parityVec 6)^[2 ^ (6 - 5)] 5 ≠ 5 := by
  decide +kernel

/-- Gao coalescence of `12, 13` at step 3 (`12→6→3→10`, `13→40→20→10`, two halvings each);
also `2^3 ≤ 12`. -/
theorem gao_control : gaoCoalesceAt 12 3 ∧ 2 ^ 3 ≤ 12 := by
  decide

/-- Thomas counts on the trivial orbit `{1, 4, 2}`: one element in class 1, none in class 5. -/
theorem orbitClassCount_control : orbitClassCount 1 0 1 = 1 ∧ orbitClassCount 1 0 5 = 0 := by
  decide

/-- Terras 1.11 sanity: at `l = 2` the predicted density is `#{odd n ≤ 4}/4 = 1/2`. -/
theorem terras_value_control :
    ((Icc 1 (2 ^ 2)).filter fun n => 2 ^ 1 < 3 ^ oddCount n 1).card = 2 := by
  decide

/-- The discrepancy bound is satisfiable (empty family, `ε = 1`) and not trivial (one point at
`0` violates `ε = 1/4` via `α = β = 0`). -/
theorem discrepancy_controls :
    discrepancyAtMost (Fin.elim0 : Fin 0 → ℝ) 1 ∧
      ¬ discrepancyAtMost (fun _ : Fin 1 => (0 : ℝ)) (1 / 4) := by
  constructor
  · intro α β h0 hαβ hβ
    simp only [Nat.cast_zero, div_zero, zero_sub, abs_neg]
    rw [abs_le]
    constructor <;> linarith
  · intro h
    have h0 := h 0 0 le_rfl le_rfl zero_le_one
    simp at h0 <;> norm_num at h0

end CollatzConjecture.LitStubs
