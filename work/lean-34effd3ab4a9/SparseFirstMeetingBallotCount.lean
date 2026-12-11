import Collatz.Community.Ledger.PeriodThreeSparseSources
import Collatz.Community.Ledger.FullHorizonBallotBounds

/-! # Sparse first meetings at every prescribed lap count, counted by ballot words

For every lap count `m ≥ 96`, every `L` and every base cofactor `u0 ∈ [1,10367]` with
`8^m u0 ≡ 92 (mod 81)` and `3^(7+2m) u0 ≡ 31 (mod 128)`, at least
`FullHorizonShare.tot gateG L` distinct parents `B = 32 n + 10`, `n = 2^(10+3m) u - 5`,
`u = u0 + 10368 t`, `t < 2^L`, lie in the original sparse set `S`, are off both crest tables,
have first synchronous meeting with `9B-1` at exactly `22+3m`, and are below
`81 * 2^(17+3m+L+5)`.

Proof: the `-5` lap keeps all iterates of `n` up to `3(m+3)` at least `n` and gives
`T^(3(m+3)) n ≥ 32768 n`; eight free steps leave `T^(17+3m) n ≥ 128 n`. Over `t`, the value
`T^(17+3m) n` runs through an affine progression of odd stride, hence realizes every
residue mod `2^L`; on each residue whose parity word passes `gateG` at every prefix the next
`L` iterates stay at least `128 n`, and seven free steps cover the binary length. Membership
in `S` is then ray 66 (`PeriodThreeSparseSources.ray_mem`), off-crest is
`PeriodThreeSparseSources.off_crest`, and the meeting clock is
`ExpandingPeriodThreeMeetings.physical_meeting` / `physical_first`. The count uses
`FullHorizonOccupancy.dyadic_ballot_total`.

Task by @kelvinleung (part lean-34effd3ab4a9); counting data on `S`, no chain link. -/

namespace CollatzConjecture.SparseFirstMeetingBallotCount

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

/-! ## Orbit arithmetic (re-proved locally; the originals are private) -/

private theorem lap {a x : ℕ} (e : x+5=8*a) :
    x ≤ shortcutStep x ∧ x ≤ shortcutStep^[2] x ∧ x ≤ shortcutStep^[3] x ∧
    shortcutStep^[3] x + 5 = 9*a := by
  have p : ¬Even x := by rw [Nat.even_iff]; omega
  have p1 : ¬Even ((3*x+1)/2) := by rw [Nat.even_iff]; omega
  have p2 : Even ((3*((3*x+1)/2)+1)/2) := by rw [Nat.even_iff]; omega
  simp only [iterate_succ_apply,iterate_zero_apply,shortcutStep,ite_eq_right p,ite_eq_right p1,ite_eq_left p2]
  omega

private theorem orbit_prefix (h : ℕ) {x u : ℕ} (e : x+5=8^h*u) :
    (∀ i ≤ 3*h, x ≤ shortcutStep^[i] x) ∧ shortcutStep^[3*h] x+5=9^h*u := by
  induction h generalizing x u with
  | zero => simpa using e
  | succ h ih =>
    have e8 : x+5=8*(8^h*u) := by rw [e,pow_succ]; ring
    obtain ⟨l1,l2,l3,last⟩ := lap e8
    have next : shortcutStep^[3] x+5=8^h*(9*u) := by rw [last]; ring
    obtain ⟨pre,fin⟩ := ih next
    constructor
    · intro i hi
      rcases Nat.lt_or_ge i 3 with lo|ge
      · interval_cases i <;> first | exact l1 | exact l2 | exact le_rfl
      · obtain ⟨j,hj⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
        rw [hj,iterate_add_apply]
        exact l3.trans (pre j (by omega))
    · rw [show 3*(h+1)=3*h+3 by omega, iterate_add_apply, fin, pow_succ]
      ring

private theorem lowerScale (h x : ℕ) : x ≤ 2^h * shortcutStep^[h] x := by
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    have one : x ≤ 2*shortcutStep x := by
      unfold shortcutStep
      split
      · rename_i hx
        rw [Nat.even_iff] at hx
        omega
      · omega
    rw [pow_succ,iterate_succ_apply]
    have := Nat.mul_le_mul_left 2 (ih (shortcutStep x))
    nlinarith only [one,this]

private theorem reserve {m : ℕ} (hm : 96 ≤ m) : 32768*8^m ≤ 9^m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) _)

private theorem noDrop {n x f : ℕ} (ok : ∀ i ≤ f, n ≤ shortcutStep^[i] x) :
    drops n f x=false := by
  induction f generalizing x with
  | zero =>
    have h : n ≤ x := ok 0 (by omega)
    simp [drops, show ¬(0<x ∧ x<n) by omega]
  | succ f ih =>
    have h : n ≤ x := ok 0 (by omega)
    have h0 : ¬(0<x ∧ x<n) := by omega
    simp only [drops,decide_eq_false h0,Bool.false_or]
    apply ih
    intro i hi
    simpa only [iterate_succ_apply] using ok (i+1) (by omega)

/-- `free e`: `e ≤ c` free steps lose at most a factor `2^c`. -/
private theorem free_steps {c e x n : ℕ} (he : e ≤ c) (big : 2^c*n ≤ x) :
    n ≤ shortcutStep^[e] x := by
  have low := lowerScale e x
  have cap : (2:ℕ)^e ≤ 2^c := Nat.pow_le_pow_right (by decide) he
  have up := Nat.mul_le_mul_right (shortcutStep^[e] x) cap
  have : 2^c*n ≤ 2^c*shortcutStep^[e] x := le_trans big (le_trans low up)
  exact Nat.le_of_mul_le_mul_left this (by positivity)

/-- A noncontracting prefix never goes below its start. -/
private theorem gate_lower {j y : ℕ} (g : 2^j ≤ 3^(shortcutOddCount j y)) :
    y ≤ shortcutStep^[j] y := by
  have h := shortcutSlope_mul_le_shortcutIterate j y
  rw [shortcutSlope_eq_three_pow] at h
  have h2 : 2^j*y ≤ 2^j*shortcutStep^[j] y :=
    le_trans (Nat.mul_le_mul_right y g) h
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

private theorem size_bound {m L u n : ℕ} (hu : u < 10368*2^L)
    (eqn : n+5=2^(10+3*m)*u) : n.size ≤ 3*(m+3)+8+L+7 := by
  apply Nat.size_le.mpr
  have p : (2:ℕ)^(3*(m+3)+8+L+7) = 2^(10+3*m)*(16384*2^L) := by
    rw [show 3*(m+3)+8+L+7 = (10+3*m)+(14+L) by omega, pow_add (2:ℕ) (10+3*m) (14+L),
      pow_add (2:ℕ) 14 L]
    ring
  have hP : 0 < (2:ℕ)^(10+3*m) := by positivity
  have hu' : u < 16384*2^L := by omega
  have := Nat.mul_lt_mul_of_pos_left hu' hP
  rw [p]
  omega

/-- Full binary-length survival for a source whose post-lap parity word is noncontracting. -/
theorem survives {m L u n : ℕ} (hm : 96 ≤ m) (hu : u < 10368*2^L)
    (eqn : n+5=2^(10+3*m)*u)
    (gate : ∀ j, 0 < j → j ≤ L →
      2^j ≤ 3^(shortcutOddCount j (shortcutStep^[17+3*m] n))) :
    drops n n.size n=false := by
  let H := m+3
  have pow8 : 8^H=2^(3*H) := by rw [show (8:ℕ)=2^3 by decide,←pow_mul]
  have eq' : n+5=8^H*(2*u) := by
    rw [eqn, pow8, show 10+3*m=3*H+1 by dsimp [H]; omega, pow_succ]; ring
  obtain ⟨pre,fin⟩ := orbit_prefix H eq'
  have res := Nat.mul_le_mul_right (2*u) (reserve (m:=H) (by dsimp [H];omega))
  have cash : 32768*n ≤ shortcutStep^[3*H] n := by
    rw [Nat.mul_assoc,←eq',←fin] at res
    omega
  have hH : H = m+3 := rfl
  have dEq : 17+3*m = 8+3*H := by dsimp [H]; omega
  let Y := shortcutStep^[17+3*m] n
  have hY : Y = shortcutStep^[8] (shortcutStep^[3*H] n) := by
    show shortcutStep^[17+3*m] n = _
    rw [dEq, iterate_add_apply]
  have Ybig : 128*n ≤ Y := by
    rw [hY]
    exact free_steps (c:=8) (e:=8) (x:=shortcutStep^[3*H] n) (n:=128*n) le_rfl
      (by rw [show (2:ℕ)^8*(128*n) = 32768*n by ring]; exact cash)
  have suffix : ∀ j ≤ L, Y ≤ shortcutStep^[j] Y := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · exact le_rfl
    · exact gate_lower (gate j jp hj)
  have hz := size_bound (m:=m) hu eqn
  apply noDrop
  intro i hi
  by_cases early : i ≤ 3*H
  · exact pre i early
  · by_cases mid : i ≤ 3*H+8
    · obtain ⟨e,he⟩ : ∃ e, i=e+3*H := ⟨i-3*H,by omega⟩
      rw [he,iterate_add_apply]
      exact free_steps (c:=8) (by omega) (by rw [show (2:ℕ)^8 = 256 by norm_num]; omega)
    · by_cases suf : i ≤ 3*H+8+L
      · obtain ⟨j,hj⟩ : ∃ j, i=j+(17+3*m) := ⟨i-(17+3*m),by omega⟩
        rw [hj,iterate_add_apply]
        have := suffix j (by omega)
        change n ≤ shortcutStep^[j] Y
        omega
      · obtain ⟨e,he⟩ : ∃ e, i=e+(L+(17+3*m)) := ⟨i-(L+(17+3*m)),by omega⟩
        rw [he,iterate_add_apply,iterate_add_apply]
        have := suffix L le_rfl
        change n ≤ shortcutStep^[e] (shortcutStep^[L] Y)
        exact free_steps (c:=7) (by omega) (by rw [show (2:ℕ)^7 = 128 by norm_num]; omega)

/-! ## Counting parity words along an odd-stride progression -/

private theorem oddCount_period' {i L : ℕ} (h : i ≤ L) (n q : ℕ) :
    shortcutOddCount i (n + 2^L*q) = shortcutOddCount i n := by
  have hpow : (2:ℕ)^L*q = 2^i*(2^(L-i)*q) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  rw [hpow, FullHorizonOccupancy.odd_count_period]

theorem prefixPass_period (g : ℕ → ℕ → Bool) {i L : ℕ} (h : i ≤ L) (n q : ℕ) :
    FullHorizonOccupancy.prefixPass g i (n + 2^L*q) = FullHorizonOccupancy.prefixPass g i n := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [FullHorizonOccupancy.prefixPass, ih (by omega), oddCount_period' h]

theorem gate_of_prefixPass (g : ℕ → ℕ → Bool) : ∀ (L n : ℕ),
    FullHorizonOccupancy.prefixPass g L n = true →
    ∀ j, 0 < j → j ≤ L → g j (shortcutOddCount j n) = true
  | 0, _, _, j, hj, hjL => by omega
  | L+1, n, h, j, hj, hjL => by
    simp only [FullHorizonOccupancy.prefixPass, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge j (L+1) with lt | ge
    · exact gate_of_prefixPass g L n h.1 j hj (by omega)
    · have e : j = L+1 := by omega
      subst e
      exact h.2

/-- The words passing every prefix test, counted on the residues `0 ≤ r < 2^L`. -/
theorem count_range (g : ℕ → ℕ → Bool) (L : ℕ) :
    ((Finset.range (2^L)).filter
      (fun r => FullHorizonOccupancy.prefixPass g L r = true)).card = FullHorizonShare.tot g L := by
  have shift (r : ℕ) : FullHorizonOccupancy.prefixPass g L (r + 2^L) =
      FullHorizonOccupancy.prefixPass g L r := by
    simpa using prefixPass_period g (le_refl L) r 1
  have hs : (2:ℕ)^(L+1) = 2^L+2^L := by rw [pow_succ]; ring
  show _ = ∑ k ∈ Finset.range (L+1), FullHorizonOccupancy.ballotCount g L k
  rw [← FullHorizonOccupancy.dyadic_ballot_total]
  apply Finset.card_nbij' (fun r => r + 2^L) (fun n => n - 2^L)
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [shift]; exact hr.2
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    obtain ⟨⟨h1,h2⟩,h3⟩ := hn
    refine ⟨by omega, ?_⟩
    rw [← shift, Nat.sub_add_cancel h1]; exact h3
  · intro r _; simp
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn
    show n - 2^L + 2^L = n
    omega

/-- Along an affine progression of odd stride, `t < 2^L` realizes every word at least once. -/
theorem count_affine (g : ℕ → ℕ → Bool) (L y0 s : ℕ) (hs : Odd s) :
    FullHorizonShare.tot g L ≤ ((Finset.range (2^L)).filter
      (fun t => FullHorizonOccupancy.prefixPass g L (y0 + s*t) = true)).card := by
  rw [← count_range]
  have reduce (t : ℕ) : FullHorizonOccupancy.prefixPass g L (y0 + s*t) =
      FullHorizonOccupancy.prefixPass g L ((y0 + s*t) % 2^L) := by
    conv_lhs => rw [← Nat.mod_add_div (y0 + s*t) (2^L)]
    exact prefixPass_period g (le_refl L) _ _
  have cop : Nat.gcd (2^L) s = 1 := by
    have h2 : ¬ 2 ∣ s := by rcases hs with ⟨k,rfl⟩; omega
    exact Nat.Coprime.pow_left L ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
  have hpos : 0 < 2^L := by positivity
  have surj := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (2^L))
    (t := Finset.range (2^L)) (fun t _ => (y0 + s*t) % 2^L)
    (fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ hpos))
    (by
      intro a b ha hb hab
      have e1 : y0 + s*a ≡ y0 + s*b [MOD 2^L] := hab
      have e2 : s*a ≡ s*b [MOD 2^L] := Nat.ModEq.add_left_cancel' y0 e1
      have e3 : a ≡ b [MOD 2^L] := Nat.ModEq.cancel_left_of_coprime cop e2
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      unfold Nat.ModEq at e3
      rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at e3)
    le_rfl
  calc _ ≤ (((Finset.range (2^L)).filter
          (fun t => FullHorizonOccupancy.prefixPass g L (y0 + s*t) = true)).image
            (fun t => (y0 + s*t) % 2^L)).card := by
        apply Finset.card_le_card
        intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
        obtain ⟨t, ht, e⟩ := surj r hr1
        have e' : (y0 + s*t) % 2^L = r := e.symm
        refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩, e'⟩
        rw [reduce, e']; exact hr2
    _ ≤ _ := Finset.card_image_le

/-! ## The family -/

private theorem pow15 (m : ℕ) : (2:ℕ)^(15+3*m) = 32*2^(10+3*m) := by
  rw [show 15+3*m = 5+(10+3*m) by omega, pow_add (2:ℕ) 5]; norm_num

private theorem pow17 (m : ℕ) : (2:ℕ)^(17+3*m) = 128*2^(10+3*m) := by
  rw [show 17+3*m = 7+(10+3*m) by omega, pow_add (2:ℕ) 7]; norm_num

private theorem big5 (m X : ℕ) (hX : 0 < X) : 5 ≤ 2^(10+3*m)*X := by
  calc 5 ≤ 2^10 := by norm_num
    _ ≤ 2^(10+3*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^(10+3*m)*X := Nat.le_mul_of_pos_right _ hX

private theorem parent_eq (m X : ℕ) (hX : 0 < X) :
    32*(2^(10+3*m)*X-5)+10 = 2^(15+3*m)*X-150 := by
  have := big5 m X hX
  rw [pow15, Nat.mul_assoc]
  omega

private theorem phase_persist {m u0 t : ℕ} (h : 3^(7+2*m)*u0 % 128 = 31) :
    3^(7+2*m)*(u0+10368*t) % 128 = 31 := by
  rw [show 3^(7+2*m)*(u0+10368*t) = 3^(7+2*m)*u0 + 128*(81*3^(7+2*m)*t) by ring,
    Nat.add_mul_mod_self_left]
  exact h

private theorem coords_persist {m u0 t : ℕ} (hm : 96 ≤ m) (h1 : 1 ≤ u0)
    (h : 8^m*u0 ≡ 92 [MOD 81]) : ∃ t', 8^m*(u0+10368*t) = 92+81*t' := by
  have ha : 8^m*(u0+10368*t) ≡ 92 [MOD 81] := by
    have e : 8^m*(u0+10368*t) = 8^m*u0 + 81*(128*8^m*t) := by ring
    unfold Nat.ModEq at h ⊢
    rw [e, Nat.add_mul_mod_self_left]
    exact h
  have high : 92 ≤ 8^m*(u0+10368*t) := calc
    92 ≤ 8^3 := by decide
    _ ≤ 8^m := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 8^m*(u0+10368*t) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨t',ht⟩ := (Nat.modEq_iff_dvd' high).mp ha.symm
  exact ⟨t', by omega⟩

private theorem member_sparse {m X t' : ℕ} (coords : 8^m*X=92+81*t')
    (surv : drops (2^(10+3*m)*X-5) (2^(10+3*m)*X-5).size (2^(10+3*m)*X-5)=false) :
    S (2^(15+3*m)*X-150) := by
  have p : 2^(3*m)=8^m := by rw [show (8:ℕ)=2^3 by decide,←pow_mul]
  have mass (a : ℕ) : 2^(a+3*m)*X=2^a*(92+81*t') := by rw [pow_add,p,Nat.mul_assoc,coords]
  have par : 2^(15+3*m)*X-150=parent PeriodThreeSparseSources.ray t' := by
    rw [mass]; change 32768*(92+81*t')-150=3014506+2654208*t'
    omega
  have src : source PeriodThreeSparseSources.ray t' = 2^(10+3*m)*X-5 := by
    rw [mass]; change 94203+82944*t' = 1024*(92+81*t')-5
    omega
  rw [par]
  apply sparse_of_request PeriodThreeSparseSources.ray_mem (by decide)
  · change (3014506+2654208*t')%144=10
    omega
  · rw [src]; exact surv

/-- The post-lap iterate is an affine function of `t` with odd stride. -/
private theorem post_lap (m u0 t : ℕ) (h1 : 1 ≤ u0) :
    shortcutStep^[17+3*m] (2^(10+3*m)*(u0+10368*t)-5) =
      shortcutStep^[17+3*m] (2^(10+3*m)*u0-5) +
        (shortcutSlope (17+3*m) (2^(10+3*m)*u0-5)*81)*t := by
  have b := big5 m u0 (by omega)
  have e : 2^(10+3*m)*(u0+10368*t)-5 = (2^(10+3*m)*u0-5) + 2^(17+3*m)*(81*t) := by
    rw [pow17, show 2^(10+3*m)*(u0+10368*t) = 2^(10+3*m)*u0 + 10368*(2^(10+3*m)*t) by ring,
      show 128*2^(10+3*m)*(81*t) = 10368*(2^(10+3*m)*t) by ring]
    omega
  rw [e, shortcutIterate_add_pow]; ring

/-- **Uniform count.** For every lap count `m ≥ 96` and every `L`, at least
`tot gateG L` distinct parents `B = 32 n + 10`, `n = 2^(10+3m)(u0+10368t) - 5`, `t < 2^L`,
lie in the original sparse set `S`, are off both crest tables, meet `9B-1` first at exactly
`22+3m`, and are below `81 * 2^(d+L+5)` with `d = 17+3m`. -/
theorem sparse_first_meetings_ballot (m L u0 : ℕ) (hm : 96 ≤ m)
    (h1 : 1 ≤ u0) (h2 : u0 ≤ 10367)
    (h81 : 8^m*u0 ≡ 92 [MOD 81]) (h128 : 3^(7+2*m)*u0 % 128 = 31) :
    ∃ F : Finset ℕ, FullHorizonShare.tot FullHorizonShare.gateG L ≤ F.card ∧
      ∀ B ∈ F, (∃ t < 2^L, B = 32*(2^(10+3*m)*(u0+10368*t)-5)+10) ∧
        S B ∧ ¬CrestLadderFamilyDeep.InFamAll B ∧
        shortcutStep^[22+3*m] B = shortcutStep^[22+3*m] (9*B-1) ∧
        (∀ i < 22+3*m, shortcutStep^[i] B ≠ shortcutStep^[i] (9*B-1)) ∧
        B < 81*2^(17+3*m+L+5) := by
  let y0 := shortcutStep^[17+3*m] (2^(10+3*m)*u0-5)
  let s := shortcutSlope (17+3*m) (2^(10+3*m)*u0-5)*81
  have hs : Odd s := by
    dsimp [s]; rw [shortcutSlope_eq_three_pow]
    exact Odd.mul (Odd.pow ⟨1, rfl⟩) ⟨40, rfl⟩
  let A := (Finset.range (2^L)).filter
    (fun t => FullHorizonOccupancy.prefixPass FullHorizonShare.gateG L (y0 + s*t) = true)
  let Bf : ℕ → ℕ := fun t => 32*(2^(10+3*m)*(u0+10368*t)-5)+10
  have inj : Function.Injective Bf := by
    intro a b hab
    have ba := big5 m (u0+10368*a) (by omega)
    have bb := big5 m (u0+10368*b) (by omega)
    have hab' : 32*(2^(10+3*m)*(u0+10368*a)-5)+10 = 32*(2^(10+3*m)*(u0+10368*b)-5)+10 := hab
    have e : 2^(10+3*m)*(u0+10368*a) = 2^(10+3*m)*(u0+10368*b) := by omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity) e
    omega
  refine ⟨A.image Bf, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj]
    exact count_affine _ L y0 s hs
  · intro B hB
    obtain ⟨t, ht, hBt⟩ := Finset.mem_image.mp hB
    obtain ⟨htr, hpass⟩ := Finset.mem_filter.mp ht
    have tL := Finset.mem_range.mp htr
    obtain ⟨X, hXd⟩ : ∃ X, X = u0+10368*t := ⟨_, rfl⟩
    have hX : 0 < X := by omega
    have hXL : X < 10368*2^L := by omega
    have par : Bf t = 2^(15+3*m)*X-150 := by
      rw [hXd]; exact parent_eq m (u0+10368*t) (by omega)
    have phase : 3^(7+2*m)*X % 128 = 31 := by rw [hXd]; exact phase_persist h128
    obtain ⟨t', coords⟩ := coords_persist (t:=t) hm h1 h81
    rw [← hXd] at coords
    have b5 := big5 m X hX
    have eqn : (2^(10+3*m)*X-5)+5 = 2^(10+3*m)*X := by omega
    have gate : ∀ j, 0 < j → j ≤ L →
        2^j ≤ 3^(shortcutOddCount j (shortcutStep^[17+3*m] (2^(10+3*m)*X-5))) := by
      intro j hj hjL
      have g := gate_of_prefixPass _ L _ hpass j hj hjL
      rw [hXd, post_lap m u0 t h1]
      exact of_decide_eq_true g
    have surv := survives hm hXL eqn gate
    have sp : S (2^(15+3*m)*X-150) := member_sparse coords surv
    have enough : 150 ≤ 2^(15+3*m)*X := by rw [pow15, Nat.mul_assoc]; omega
    have dv : 2^26 ∣ (2^(15+3*m)*X-150)+150 := by
      rw [Nat.sub_add_cancel enough]
      exact (pow_dvd_pow 2 (by omega : 26 ≤ 15+3*m)).trans (dvd_mul_right _ _)
    have bound : 2^(15+3*m)*X-150 < 81*2^(17+3*m+L+5) := by
      have e : 81*2^(17+3*m+L+5) = 2^(15+3*m)*(10368*2^L) := by
        rw [show 17+3*m+L+5 = (15+3*m)+(7+L) by omega, pow_add (2:ℕ) (15+3*m) (7+L),
          pow_add (2:ℕ) 7 L]
        ring
      have := Nat.mul_lt_mul_of_pos_left hXL (show 0 < 2^(15+3*m) by positivity)
      omega
    have eB : B = 2^(15+3*m)*X-150 := hBt.symm.trans par
    rw [eB]
    refine ⟨⟨t, tL, par.symm⟩, sp, PeriodThreeSparseSources.off_crest dv, ?_, ?_, bound⟩
    · exact ExpandingPeriodThreeMeetings.physical_meeting m X _ hX rfl phase
    · exact ExpandingPeriodThreeMeetings.physical_first m X _ hX rfl phase

#print axioms sparse_first_meetings_ballot

end CollatzConjecture.SparseFirstMeetingBallotCount
