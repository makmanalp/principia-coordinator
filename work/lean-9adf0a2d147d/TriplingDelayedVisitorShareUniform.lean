import Collatz.Community.Ledger.TriplingDelayedVisitorShare

/-! # A uniform positive share for the five-step visitor at every high odd-run length

Generalizes `DelayedVisitorShare.positive_share` (odd-run length 76) to every prescribed
odd-run length `q ≥ 208`.  Statement and proof plan: @uimspeedrun (Principia part
lean-9adf0a2d147d); the q = 76 proof this follows is `DelayedVisitorShare`.  For each such `q`
and every cutoff `X ≥ 2^(q+125)`, the actual sparse parents up to `X` are at most
`18822·24·2^(q+130)` times the number of indices `k` with `B = 10+144k ≤ X`, `S B`, both earlier
long-run certificates failing, the upper forward test failing, and an exact five-step paid
witness with odd-run length exactly `q` (`w` odd).  The families for different `q` are disjoint
(`counted_disjoint`), and each counted index is `DelayedTwentyOneVisitor.Paid` (`paid_of_mem`).
-/
namespace CollatzConjecture.DelayedVisitorShareUniform
open Function Finset FullHorizonOccupancy FullHorizonShare TriplingOneFamilySparseRequests
open private excludes_two from Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor
open private step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

private theorem step_add_double (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if Even r then 1 else 3) * t := by
  have he : Even (r + 2 * t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

theorem slope_congr (k r t : ℕ) : shortcutSlope k (r + 2^k*t) = shortcutSlope k r := by
  induction k generalizing r t with
  | zero => rfl
  | succ k ih =>
    rw [show r + 2^(k+1)*t = r + 2*(2^k*t) by ring]
    have he : Even (r + 2*(2^k*t)) ↔ Even r := by
      generalize 2^k*t = u; simp only [Nat.even_iff]; omega
    have hi : (if Even (r + 2*(2^k*t)) then 1 else 3) = (if Even r then 1 else 3) := by
      simp only [he]
    rw [shortcutSlope, shortcutSlope, hi, step_add_double,
      show (if Even r then 1 else 3) * (2^k*t) = 2^k*((if Even r then 1 else 3)*t) by ring, ih]

theorem slope_add (a b n : ℕ) :
    shortcutSlope (a+b) n = shortcutSlope a n * shortcutSlope b (shortcutStep^[a] n) := by
  induction a generalizing n with
  | zero => simp [shortcutSlope]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega, shortcutSlope, shortcutSlope, ih, iterate_succ_apply]
    ring

theorem slope_pos (k n : ℕ) : 0 < shortcutSlope k n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih => rw [shortcutSlope]; exact Nat.mul_pos (by split_ifs <;> norm_num) (ih _)

theorem slope_tower (a : ℕ) : ∀ w, 0 < w → shortcutSlope a (2^a*w-1) = 3^a := by
  induction a with
  | zero => intro w _; simp [shortcutSlope]
  | succ a ih =>
    intro w wp
    have hu : 0 < 2^a*w := Nat.mul_pos (by positivity) wp
    have odd : ¬Even (2^(a+1)*w-1) := by
      rw [show 2^(a+1)*w = 2*(2^a*w) by ring]
      generalize 2^a*w = u at hu ⊢
      simp only [Nat.even_iff]; omega
    have st : shortcutStep (2^(a+1)*w-1) = 2^a*(3*w)-1 := by
      rw [shortcutStep, if_neg odd, show 2^(a+1)*w = 2*(2^a*w) by ring,
        show 2^a*(3*w) = 3*(2^a*w) by ring]
      generalize 2^a*w = u at hu ⊢
      omega
    rw [shortcutSlope, if_neg odd, st, ih _ (by omega), pow_succ]
    ring

private theorem three_pow (q : ℕ) (hq : 208 ≤ q) : 2^(q+104) ≤ 3^q := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 208+e+104 = 312+e by omega, pow_add, pow_add]
  exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) e)

/-- The row-zero source `39+1152·j0` never contracts during its first `q+111` steps: seven
head steps, `q` odd steps, then the reserve `3^q ≥ 2^(q+104)`. -/
private theorem forced (q : ℕ) (hq : 208 ≤ q) (j0 w0 : ℕ) (wp : 0 < w0)
    (run : 77+2187*j0 = 2^q*w0) :
    ∀ i, i ≤ q+111 → 2^i ≤ shortcutSlope i (39+1152*j0) := by
  have head : ∀ i : Fin 8, 2^i.val ≤ shortcutSlope i.val 39 := by decide +kernel
  have s7 : shortcutSlope 7 (39+1152*j0) = 243 := by
    rw [show 39+1152*j0 = 39+2^7*(9*j0) by ring, slope_congr]; decide +kernel
  have i7 : shortcutStep^[7] (39+1152*j0) = 2^q*w0-1 := by
    rw [show 39+1152*j0 = 39+2^7*(9*j0) by ring, shortcutIterate_add_pow]
    have a : shortcutStep^[7] 39 = 76 := by decide +kernel
    have b : shortcutSlope 7 39 = 243 := by decide +kernel
    rw [a, b]; omega
  have mid : ∀ a, a ≤ q → shortcutSlope (7+a) (39+1152*j0) = 243*3^a := by
    intro a ha
    rw [slope_add, s7, i7, show 2^q*w0 = 2^a*(2^(q-a)*w0) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ha],
      slope_tower a _ (Nat.mul_pos (by positivity) wp)]
  intro i hi
  by_cases h7 : i ≤ 7
  · have e : 39+1152*j0 = 39+2^i*(2^(7-i)*(9*j0)) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h7]; ring
    rw [e, slope_congr]; exact head ⟨i, by omega⟩
  by_cases hq7 : i ≤ q+7
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ i by omega)
    rw [mid a (by omega), pow_add]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) a)
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 7+q ≤ i by omega)
    rw [slope_add, mid q le_rfl]
    have hb := slope_pos b (shortcutStep^[7+q] (39+1152*j0))
    have t3 := three_pow q hq
    calc 2^(7+q+b) ≤ 2^(q+111) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 128*2^(q+104) := by rw [show q+111 = (q+104)+7 by omega, pow_add]; ring
      _ ≤ 243*3^q := by omega
      _ ≤ 243*3^q*shortcutSlope b _ := Nat.le_mul_of_pos_right _ hb

/-- The dyadic class `j0 mod 2^(q+104)` of the five-step paid witness at odd-run length `q`. -/
private theorem solve (q : ℕ) (hq : 208 ≤ q) : ∃ j0 w0 t0 : ℕ, j0 < 2^(q+104) ∧ 0 < w0 ∧
    77+2187*j0 = 2^q*w0 ∧ 3^(q-21)*w0 = 8571+2^104*t0 := by
  have hodd : Odd (3^(q-14)) := Odd.pow (by decide)
  obtain ⟨j0, hj, hd⟩ := dvd_solve (3^(q-14)) (3^(q-21)*77 + (2^104-8571)*2^q) (q+104) hodd
  have e3 : 3^(q-14) = 3^(q-21)*2187 := by
    rw [show q-14 = (q-21)+7 by omega, pow_add]; norm_num
  have key : 3^(q-21)*77 + (2^104-8571)*2^q + 3^(q-14)*j0 =
      (77+2187*j0)*3^(q-21) + (2^104-8571)*2^q := by rw [e3]; ring
  rw [key] at hd
  have hq2 : 2^q ∣ 2^(q+104) := Nat.pow_dvd_pow 2 (by omega)
  have h1 : 2^q ∣ (77+2187*j0)*3^(q-21) :=
    (Nat.dvd_add_left (dvd_mul_left _ _)).mp (hq2.trans hd)
  have cop : Nat.Coprime (2^q) (3^(q-21)) := Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨w0, hw⟩ := cop.dvd_of_dvd_mul_right h1
  have wp : 0 < w0 := by
    rcases Nat.eq_zero_or_pos w0 with h0|h0
    · rw [h0, mul_zero] at hw; omega
    · exact h0
  rw [hw, pow_add, show 2^q*w0*3^(q-21) + (2^104-8571)*2^q =
    2^q*(3^(q-21)*w0 + (2^104-8571)) by ring] at hd
  obtain ⟨s, hs⟩ := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^q)).mp hd
  refine ⟨j0, w0, s-1, hj, wp, hw, ?_⟩
  generalize 3^(q-21)*w0 = E at hs ⊢
  norm_num at hs ⊢
  omega

private theorem row {k n : ℕ} (ns : n=39+576*k) (kp : 0<k) (live : Live n) :
    let B := 10+144*k
    TriplingMersenneSupport.S B ∧
    ¬TriplingForwardEndpointResidual.forwardTest B (9*B-1) := by
  intro B
  have bn : n=4*B-1 := by dsimp only [B]; omega
  have src : source (⟨615,576,154,144⟩ : RequestRay) (k-1)=n := by
    change 615+576*(k-1)=n; omega
  have par : parent (⟨615,576,154,144⟩ : RequestRay) (k-1)=B := by
    change 154+144*(k-1)=10+144*k; omega
  constructor
  · change sparse Nat.size TriplingMersenneSupport.paperRequests B=true
    rw [sparse_size_eq_log2,←par]
    apply sparse_of_request SparseShare.row_zero_mem (by decide)
    · rw [par]; change (10+144*k)%144=10; omega
    · rw [src]; exact (live_iff_drops live.1).mp live
  · rintro ⟨i,hi,pos,fee⟩
    have bp : B≠0 := by dsimp only [B]; omega
    have logtwo : 2≤B.log2 := (Nat.le_log2 bp).mpr (by dsimp only [B]; omega)
    have powle := Nat.log2_self_le bp
    have four : 4 ∣ 2^B.log2 := Nat.pow_dvd_pow 2 logtwo
    have ne : 2^B.log2≠B := by
      intro eq; rw [eq] at four; dsimp only [B] at four; omega
    have more : 2^(B.log2+2)≤n := by rw [pow_add]; omega
    have logn := (Nat.le_log2 live.1.ne').mpr more
    have head : shortcutStep^[2] n=9*B-1 := by
      change shortcutStep (shortcutStep n)=_
      rw [show n=2*(19+288*k)+1 by omega,step_odd,
        show 3*(19+288*k)+2=2*(29+432*k)+1 by omega,step_odd]
      dsimp only [B]; omega
    have high := live.2 (i+2) (by omega)
    rw [iterate_add_apply,head] at high
    omega

/-- Indices of sparse parents up to `X` that carry an exact five-step paid witness at
odd-run length exactly `q` (with `w` odd), on which both earlier long-run certificates and
the upper forward test fail. -/
noncomputable def counted (q X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter fun k =>
    let B := 10+144*k
    B≤X ∧ TriplingMersenneSupport.S B ∧
    ¬TwentyOneVisitor.Paid k ∧ ¬SynchronizedCollateral.ClockTwoPaid k ∧
    ¬TriplingForwardEndpointResidual.forwardTest B (9*B-1) ∧
    ∃ j w t : ℕ, k=2*j ∧ Odd w ∧ 77+2187*j=2^q*w ∧ 3^(q-21)*w=8571+2^104*t

private theorem window_count (q : ℕ) (hq : 208 ≤ q) (m X : ℕ) (hx : 2^(m+q+125)≤X) :
    tot dyadicBarrier m ≤ 4*(counted q X).card := by
  classical
  obtain ⟨j0,w0,t0,hj,wp,run,phase⟩ := solve q hq
  have e1 : 2^(q+111) = 128*2^(q+104) := by ring
  have hC : 39+1152*j0 + 2*(2^(q+111)*9) ≤ 2^(q+111+5) := by
    rw [e1, show 2^(q+111+5) = 4096*2^(q+104) by ring]
    generalize 2^(q+104) = P at hj ⊢
    omega
  have h := class_window_lower (39+1152*j0) (q+111) 9 5 8 m (by decide)
    (forced q hq j0 w0 wp run) hC (by norm_num)
  have h104 : Even ((2:ℕ)^104) := Nat.even_pow.mpr ⟨even_two, by norm_num⟩
  have wodd : Odd w0 := by
    have h3 : Odd (3^(q-21)*w0) := by
      rw [phase]; exact Odd.add_even (by decide) (h104.mul_right _)
    exact (Nat.odd_mul.mp h3).2
  apply h.trans
  apply Nat.mul_le_mul_left
  let M := 2^(q+111)*9
  let W := (Finset.Ico (39+1152*j0+2^(q+111)*(9*2^(m+8+1)))
      (39+1152*j0+2^(q+111)*(9*(2*2^(m+8+1))))).filter
    (fun n => Nat.ModEq M n (39+1152*j0) ∧ Live n)
  have NM : 39+1152*j0 < M := by
    dsimp only [M]; rw [e1]; generalize 2^(q+104) = P at hj ⊢; omega
  have facts (n : ℕ) (mem : n∈W) : ∃ k, n=39+576*k ∧ 0<k ∧ n≤X ∧ Live n ∧
      ∃ j w t : ℕ, k=2*j ∧ Odd w ∧ 77+2187*j=2^q*w ∧ 3^(q-21)*w=8571+2^104*t := by
    obtain ⟨hI,hm,hl⟩ := Finset.mem_filter.mp mem
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hI
    have hr : n % M = 39+1152*j0 := by
      have h' : n % M = (39+1152*j0) % M := hm
      rw [h', Nat.mod_eq_of_lt NM]
    obtain ⟨v, hv⟩ : ∃ v, n = 39+1152*j0 + M*v := ⟨n/M, by
      conv_lhs => rw [← Nat.mod_add_div n M]
      rw [hr]⟩
    have jp : 0 < j0 := by
      rcases Nat.eq_zero_or_pos j0 with h0|h0
      · exfalso; rw [h0] at run
        have : 2^q ≤ 2^q*w0 := Nat.le_mul_of_pos_right _ wp
        have : 128 ≤ 2^q := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 7 ≤ q by omega))
        omega
      · exact h0
    refine ⟨2*(j0+2^(q+104)*v), ?_, ?_, ?_, hl, j0+2^(q+104)*v,
      w0+2187*2^104*v, t0+3^(q-21)*2187*v, rfl, ?_, ?_, ?_⟩
    · rw [hv]; dsimp only [M]; rw [e1]; ring
    · omega
    · have eU : 2^(q+111)*(9*(2*2^(m+8+1))) = 1179648*(2^(q+104)*2^m) := by
        ring
      have eX : 2^(m+q+125) = 2097152*(2^(q+104)*2^m) := by
        ring
      rw [eU] at up
      rw [eX] at hx
      have pq : 2^(q+104) ≤ 2^(q+104)*2^m := Nat.le_mul_of_pos_right _ (by positivity)
      generalize 2^(q+104)*2^m = R at up hx pq
      generalize 2^(q+104) = P at hj pq
      omega
    · exact wodd.add_even ((h104.mul_left 2187).mul_right _)
    · have ex : 2^q*(w0+2187*2^104*v) = 2^q*w0 + 2187*(2^q*2^104*v) := by ring
      rw [ex, ← run, pow_add]; ring
    · have ex : 3^(q-21)*(w0+2187*2^104*v) =
          3^(q-21)*w0 + 2^104*(3^(q-21)*2187*v) := by ring
      rw [ex, phase]; ring
  apply Finset.card_le_card_of_injOn (fun n => (n-39)/576)
  · intro n hn
    obtain ⟨k,en,kp,nle,hl,wit⟩ := facts n hn
    have ⟨j,_,_,hk,_⟩ := wit
    have ix : (n-39)/576=k := by omega
    have r := row en kp hl
    have ex := excludes_two j
    change (n-39)/576 ∈ counted q X
    rw [ix]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),by omega,r.1,?_,?_,r.2,wit⟩
    · rw [hk]; exact ex.1
    · rw [hk]; exact ex.2
  · intro a ha b hb eq
    obtain ⟨ka,ea,_⟩ := facts a ha
    obtain ⟨kb,eb,_⟩ := facts b hb
    change (a-39)/576=(b-39)/576 at eq
    omega

/-- For every prescribed odd-run length `q ≥ 208` and every cutoff from `2^(q+125)` on, the
five-step certificate at odd-run length exactly `q` buys a positive share of the actual sparse
parents, with the constant `18822·24·2^(q+130)`.  Both preceding long-run certificates and the
upper forward test fail throughout the counted set. -/
theorem positive_share (q : ℕ) (hq : 208 ≤ q) (X : ℕ) (hX : 2^(q+125)≤X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(q+130)*(counted q X).card := by
  classical
  have one : 1 ≤ 2^(q+125) := Nat.one_le_two_pow
  have nx : X≠0 := by omega
  have logx : q+125≤X.log2 := (Nat.le_log2 nx).mpr hX
  let m := X.log2-(q+125)
  have he : m+q+125=X.log2 := by dsimp only [m]; omega
  have lim : 2^(m+q+125)≤X := he ▸ Nat.log2_self_le nx
  have w := window_count q hq m X lim
  have big : 51208120046 ≤ X := le_trans (le_trans (by norm_num : 51208120046 ≤ 2^333)
    (Nat.pow_le_pow_right (by norm_num) (by omega))) hX
  have count := SymmetricShare.sparse_le_tot X big
  have mult := tot_add_le dyadicBarrier m (q+130)
  rw [show m+(q+130)=X.log2+5 by omega] at mult
  calc
    _ ≤ 18822*(6*(2^(q+130)*(4*(counted q X).card))) :=
      count.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (mult.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

/-- Every counted index carries the five-step paid certificate. -/
theorem paid_of_mem {q X k : ℕ} (hq : 62 ≤ q) (hk : k ∈ counted q X) :
    DelayedTwentyOneVisitor.Paid k := by
  classical
  obtain ⟨_, _, _, _, _, _, j, w, t, rfl, wo, run, phase⟩ := Finset.mem_filter.mp hk
  apply DelayedTwentyOneVisitor.paid_of_phase (r:=q-21) (w:=w) (t:=t) (by omega) wo.pos
  · rw [show q-21+21 = q by omega]; exact run
  · exact phase

private theorem adic_lt {a b w w' : ℕ} (hw : Odd w) (lt : a < b) (h : 2^a*w = 2^b*w') :
    False := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [show a+d+1 = a+(d+1) by omega, pow_add, mul_assoc] at h
  have e := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rw [e, pow_succ] at hw
  exact (Nat.not_even_iff_odd.mpr hw) ⟨2^d*w', by ring⟩

/-- The counted families at different odd-run lengths are disjoint. -/
theorem counted_disjoint {q q' X : ℕ} (hne : q ≠ q') :
    Disjoint (counted q X) (counted q' X) := by
  classical
  rw [Finset.disjoint_left]
  intro k h1 h2
  obtain ⟨_, _, _, _, _, _, j, w, t, hk, wo, run, -⟩ := Finset.mem_filter.mp h1
  obtain ⟨_, _, _, _, _, _, j', w', t', hk', wo', run', -⟩ := Finset.mem_filter.mp h2
  have hj : j = j' := by omega
  subst hj
  have key : 2^q*w = 2^q'*w' := run.symm.trans run'
  rcases lt_trichotomy q q' with lt|eq|gt
  · exact adic_lt wo lt key
  · exact hne eq
  · exact adic_lt wo' gt key.symm

#print axioms positive_share
#print axioms paid_of_mem
#print axioms counted_disjoint
end CollatzConjecture.DelayedVisitorShareUniform
