import Collatz.Community.Ledger.EvenCallbackSizeRecursion
import Collatz.Community.Ledger.HeightThreeOuterWallet

/-! # The outer height-three wallet needs only the physically unpaid callbacks

`HeightThreeOuterWallet.residual B X` keeps every even callback c = 10+288k < X
with W B ≤ W c that the common-clock classifier `Accepted` rejects. By
`EvenCallbackSizeRecursion.pay`, a physically `Paid` callback needs only the
even comparisons at strictly smaller sources. So a secondary strong induction
on k discards every Paid callback at a fixed outer parent B, with no wallet
room hypothesis. The residual left is a subset of the old one, since
`Accepted → Paid`. -/
namespace CollatzConjecture.EvenCallbackOuterWallet
open Function Finset HeightThreeNormalForm EvenCoverParentDensity EvenCoverActualParent
open WholeParentPowerBlocks TriplingNineStackedThree

/-- Even callbacks below X, priced at or above the outer parent B, that are
not physically Paid. -/
def residual (B X : ℕ) : Finset ℕ :=
  (range X).filter fun c => c%288=10 ∧ W B≤W c ∧ EvenCallbackSizeRecursion.Paid c ≠ true

theorem residual_subset (B X : ℕ) :
    residual B X ⊆ HeightThreeOuterWallet.residual B X := by
  intro c hc
  obtain ⟨mem,phase,rank,off⟩:=mem_filter.mp hc
  exact mem_filter.mpr ⟨mem,phase,rank,fun acc => off (EvenCallbackSizeRecursion.accepted_paid acc)⟩

theorem residual_count {B X : ℕ} (large : cutoff≤X) :
    (residual B X).card^20 ≤ constant*X^19 :=
  (Nat.pow_le_pow_left (card_le_card (residual_subset B X)) 20).trans
    (HeightThreeOuterWallet.residual_count large)

/-- Secondary strong induction on size: at a fixed outer parent B, every even
comparison below X follows from the agreement below B and the unpaid
residual. -/
theorem low0 {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (B X : ℕ) (below : TriplingAgreementBelowWith W P B)
    (unpaid : ∀ c∈residual B X, P c ↔ P (9*c-1)) :
    ∀ k, 10+288*k < X → (P (10+288*k) ↔ P (9*(10+288*k)-1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro inside
    by_cases cheap : W (10+288*k) < W B
    · exact below _ (by omega) (by omega) cheap
    by_cases paid : EvenCallbackSizeRecursion.Paid (10+288*k) = true
    · exact EvenCallbackSizeRecursion.pay inv paid (fun m hm => ih m (by omega) (by omega))
    exact unpaid _ (mem_filter.mpr ⟨mem_range.mpr inside,by omega,by omega,paid⟩)

/-- Spend from one outer parent on every n ≤ N, checking only the unpaid
callbacks. Unlike `HeightThreeOuterWallet.funded`, no room bound
196609·N ≤ W B + 2 is needed. -/
theorem funded {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (B N : ℕ) (below : TriplingAgreementBelowWith W P B)
    (unpaid : ∀ c∈residual B (196609*N), P c ↔ P (9*c-1))
    {n : ℕ} (pos : 0<n) (limit : n≤N) : P n ↔ P 1 :=
  EvenCoverCert.invariant_below_of_low0 inv N
    (fun k hk => low0 inv B (196609*N) below unpaid k hk) n pos limit

private theorem label {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

/-- Both arms at independent clocks, against the smaller unpaid residual. -/
theorem both {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (B N l r : ℕ)
    (below : TriplingAgreementBelowWith W P B)
    (unpaid : ∀ c∈residual B (196609*N), P c ↔ P (9*c-1))
    (lo : 0<shortcutStep^[l] B ∧ shortcutStep^[l] B≤N)
    (hi : 0<shortcutStep^[r] (9*B-1) ∧ shortcutStep^[r] (9*B-1)≤N) :
    P B ↔ P (9*B-1) := by
  have left:=funded inv B N below unpaid lo.1 lo.2
  have right:=funded inv B N below unpaid hi.1 hi.2
  exact ((label inv l B).trans left).trans ((label inv r (9*B-1)).trans right).symm

/-- The height-three lower arm at the actual source, against the smaller
residual. -/
theorem lower {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (i : ℕ) (below : TriplingAgreementBelowWith W P (source i))
    (unpaid : ∀ c∈residual (source i) (HeightThreeOuterWallet.cap i),
      P c ↔ P (9*c-1)) :
    P (source i) ↔ P 1 := by
  have shift:=label inv 2 (source i)
  rw [HeightThreeOuterWallet.two] at shift
  apply shift.trans
  have pos : 0<source i/4 := by
    unfold source;omega
  exact funded inv _ (source i/4) below unpaid pos le_rfl

#print axioms residual_subset
#print axioms residual_count
#print axioms low0
#print axioms funded
#print axioms both
#print axioms lower
end CollatzConjecture.EvenCallbackOuterWallet

/-! # The cofinal family c = 2^(768+6t) − 2147958 is Paid but not Accepted

`EvenCallbackSizeRecursion.family_paid` shows that c = 2^(768+6t) − 2147958 is
physically Paid at the separate clocks (37,42). Here we show that the old
common-clock classifier `EvenCoverParentDensity.Accepted` rejects every member,
so the Paid residual is strictly smaller than the Accepted one on an infinite family.

Write u = 8^(242+2t), so c = 2^42·u − 2147958. For clocks j ≤ 42 both arms are
affine in u − 1, and a finite check gives x < y, x > 2 and x ≥ u − 1. From clock 42
the lower arm is 3^14·u − 1 and runs as 3^(14+i)·2^(3n−i) − 1, so x + 1 ≡ 0 mod 27.
The upper arm is 3^15·u − 7 and laps the negative cycle −7 → −10 → −5. So y + 1
is congruent to −6, −9 or −4 mod 27, and x ≠ y. The lower arm stays at least
3^14·u − 1, far above c / budget, so no clock is Ready. -/
namespace CollatzConjecture.EvenCallbackStrictFamily
open Function EvenCoverParentDensity

private theorem even_step {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem odd_step {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

/-- The lower odd run. -/
theorem low_run (k : ℕ) : ∀ w, 0 < w → shortcutStep^[k] (2^k*w-1) = 3^k*w-1 := by
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    have e1 : 2^(k+1)*w = 2*(2^k*w) := by ring
    have e2 : 3^(k+1)*w = 3^k*(3*w) := by ring
    have e3 : 2^k*(3*w) = 3*(2^k*w) := by ring
    have p : 0 < 2^k*w := by positivity
    have step : shortcutStep (2^(k+1)*w-1) = 2^k*(3*w)-1 := by
      rw [e1, e3, odd_step (by omega)]; omega
    rw [iterate_succ_apply, step, ih (3*w) (by omega), e2]

/-- One lap of the negative cycle −7 → −10 → −5. -/
theorem lap (m : ℕ) (hm : 0 < m) : shortcutStep (8*m-7) = 12*m-10 ∧
    shortcutStep (12*m-10) = 6*m-5 ∧ shortcutStep (6*m-5) = 9*m-7 := by
  refine ⟨?_,?_,?_⟩
  · rw [odd_step (by omega)]; omega
  · rw [even_step (by omega)]; omega
  · rw [odd_step (by omega)]; omega

theorem lap3 (m : ℕ) (hm : 0 < m) : shortcutStep^[3] (8*m-7) = 9*m-7 := by
  obtain ⟨a,b,c⟩ := lap m hm
  change shortcutStep (shortcutStep (shortcutStep (8*m-7))) = 9*m-7
  rw [a,b,c]

theorem up_run (l : ℕ) : ∀ w, 0 < w → shortcutStep^[3*l] (8^l*w-7) = 9^l*w-7 := by
  induction l with
  | zero => intro w _; simp
  | succ l ih =>
    intro w hw
    have p : 0 < 8^l*w := by positivity
    have e1 : 8^(l+1)*w = 8*(8^l*w) := by ring
    have e2 : 9*(8^l*w) = 8^l*(9*w) := by ring
    have e3 : 9^(l+1)*w = 9^l*(9*w) := by ring
    rw [show 3*(l+1) = 3*l+3 by ring, iterate_add_apply, e1, lap3 _ p, e2,
      ih (9*w) (by omega), e3]

private theorem early_facts : ∀ j, j < 43 →
    2 < shortcutStep^[j] 4398044363146 ∧
    shortcutStep^[j] 4398044363146 < shortcutStep^[j] 39582399268313 ∧
    1 ≤ shortcutSlope j 4398044363146 ∧
    shortcutSlope j 4398044363146 ≤ 9 * shortcutSlope j 39582399268313 := by
  decide +kernel

private theorem budget_big : 8796093022208 ≤ CommonRankParentTail.budget := by decide +kernel

/-- Every clock up to 42+3n: the lower arm is large, exceeds 2, and differs from the
upper arm. -/
theorem key (n j u : ℕ) (hu : u = 8^n) (hn : 1 ≤ n) (hj : j ≤ 42+3*n) :
    4398046511104*u - 2147958 ≤
        CommonRankParentTail.budget * shortcutStep^[j] (4398046511104*u - 2147958) ∧
      2 < shortcutStep^[j] (4398046511104*u - 2147958) ∧
      shortcutStep^[j] (4398046511104*u - 2147958) ≠
        shortcutStep^[j] (9*(4398046511104*u - 2147958)-1) := by
  have big := budget_big
  have u8 : 8 ≤ u := by
    rw [hu]
    calc (8:ℕ) = 8^1 := by norm_num
      _ ≤ 8^n := Nat.pow_le_pow_right (by norm_num) hn
  generalize hcdef : 4398046511104*u - 2147958 = c
  by_cases early : j ≤ 42
  · obtain ⟨f1,f2,f3,f4⟩ := early_facts j (by omega)
    have split : 2^j*2^(42-j) = 4398046511104 := by
      rw [← pow_add, Nat.add_sub_cancel' early]; norm_num
    have hc : c = 4398044363146 + 2^j*(2^(42-j)*(u-1)) := by
      rw [show 2^j*(2^(42-j)*(u-1)) = 2^j*2^(42-j)*(u-1) by ring, split]; omega
    have hy : 9*c-1 = 39582399268313 + 2^j*(2^(42-j)*(9*(u-1))) := by
      rw [show 2^j*(2^(42-j)*(9*(u-1))) = 2^j*2^(42-j)*(9*(u-1)) by ring, split]; omega
    have ex : shortcutStep^[j] c = shortcutStep^[j] 4398044363146 +
        shortcutSlope j 4398044363146 * (2^(42-j)*(u-1)) := by
      rw [hc, shortcutIterate_add_pow]
    have ey : shortcutStep^[j] (9*c-1) = shortcutStep^[j] 39582399268313 +
        shortcutSlope j 39582399268313 * (9*(2^(42-j)*(u-1))) := by
      rw [hy, shortcutIterate_add_pow]; ring
    rw [ex, ey]
    generalize hQ : 2^(42-j)*(u-1) = Q
    have Qge : u-1 ≤ Q := by
      rw [← hQ]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have sQ : Q ≤ shortcutSlope j 4398044363146 * Q := Nat.le_mul_of_pos_left _ (by omega)
    have cmp : shortcutSlope j 4398044363146 * Q ≤
        shortcutSlope j 39582399268313 * (9*Q) := by
      have := Nat.mul_le_mul_right Q f4
      rw [show shortcutSlope j 39582399268313 * (9*Q) =
        9 * shortcutSlope j 39582399268313 * Q by ring]
      exact this
    have lowx : u-1 ≤ shortcutStep^[j] 4398044363146 + shortcutSlope j 4398044363146 * Q := by
      omega
    have pay := Nat.mul_le_mul big lowx
    refine ⟨?_, by omega, by omega⟩
    have : c ≤ 8796093022208 * (u-1) := by omega
    exact this.trans pay
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 42 := ⟨j-42, by omega⟩
    have hi : i ≤ 3*n := by omega
    have p42 : (2:ℕ)^42 = 4398046511104 := by norm_num
    have hc : c = 4398044363146 + 2^42*(u-1) := by rw [p42]; omega
    have hy : 9*c-1 = 39582399268313 + 2^42*(9*(u-1)) := by rw [p42]; omega
    have at42 : shortcutStep^[42] c = 4782969*u-1 := by
      rw [hc, shortcutIterate_add_pow,
        show shortcutStep^[42] 4398044363146 = 4782968 by decide +kernel,
        show shortcutSlope 42 4398044363146 = 4782969 by decide +kernel]
      omega
    have up42 : shortcutStep^[42] (9*c-1) = 14348907*u-7 := by
      rw [hy, shortcutIterate_add_pow,
        show shortcutStep^[42] 39582399268313 = 14348900 by decide +kernel,
        show shortcutSlope 42 39582399268313 = 1594323 by decide +kernel]
      omega
    rw [iterate_add_apply, iterate_add_apply, at42, up42]
    have u2pow : u = 2^i * 2^(3*n-i) := by
      rw [hu, ← pow_add, Nat.add_sub_cancel' hi, pow_mul]; norm_num
    have lowEq : shortcutStep^[i] (4782969*u-1) = 27*(3^i*(177147*2^(3*n-i)))-1 := by
      rw [show 4782969*u = 2^i*(4782969*2^(3*n-i)) by rw [u2pow]; ring,
        low_run i (4782969*2^(3*n-i)) (by positivity),
        show 3^i*(4782969*2^(3*n-i)) = 27*(3^i*(177147*2^(3*n-i))) by ring]
    have grow : u ≤ 3^i*2^(3*n-i) := by
      rw [u2pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)
    have lowBig : 4782969*u ≤ 27*(3^i*(177147*2^(3*n-i))) := by
      have e : 27*(3^i*(177147*2^(3*n-i))) = 4782969*(3^i*2^(3*n-i)) := by ring
      rw [e]; exact Nat.mul_le_mul_left _ grow
    have Apos : 0 < 3^i*(177147*2^(3*n-i)) := by positivity
    rw [lowEq]
    generalize hA : 3^i*(177147*2^(3*n-i)) = A at lowBig Apos ⊢
    obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < 3 ∧ i = r + 3*l :=
      ⟨i/3, i%3, Nat.mod_lt _ (by norm_num), by omega⟩
    have hl : l ≤ n := by omega
    have u8l : u = 8^l * 8^(n-l) := by rw [hu, ← pow_add, Nat.add_sub_cancel' hl]
    have upEq : shortcutStep^[3*l] (14348907*u-7) = 27*(9^l*(531441*8^(n-l)))-7 := by
      rw [show 14348907*u = 8^l*(14348907*8^(n-l)) by rw [u8l]; ring,
        up_run l (14348907*8^(n-l)) (by positivity),
        show 9^l*(14348907*8^(n-l)) = 27*(9^l*(531441*8^(n-l))) by ring]
    rw [iterate_add_apply, upEq]
    have ready : c ≤ CommonRankParentTail.budget * (27*A-1) := by
      have h1 := Nat.mul_le_mul big (show 4782969*u-1 ≤ 27*A-1 by omega)
      have : c ≤ 8796093022208 * (4782969*u-1) := by omega
      exact this.trans h1
    refine ⟨ready, by omega, ?_⟩
    obtain h0 | h1 | h2 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · subst h0
      change 27*A-1 ≠ 27*(9^l*(531441*8^(n-l)))-7
      have : 0 < 9^l*(531441*8^(n-l)) := by positivity
      omega
    · subst h1
      obtain ⟨d, hd⟩ : ∃ d, n - l = d + 1 := ⟨n-l-1, by omega⟩
      have mp : 0 < 9^l*(531441*8^d) := by positivity
      have em : 27*(9^l*(531441*8^(n-l)))-7 = 8*(27*(9^l*(531441*8^d)))-7 := by
        rw [hd, pow_succ, show 27*(9^l*(531441*(8^d*8))) = 8*(27*(9^l*(531441*8^d))) by ring]
      rw [em]
      change 27*A-1 ≠ shortcutStep (8*(27*(9^l*(531441*8^d)))-7)
      rw [(lap (27*(9^l*(531441*8^d))) (by omega)).1]
      omega
    · subst h2
      obtain ⟨d, hd⟩ : ∃ d, n - l = d + 1 := ⟨n-l-1, by omega⟩
      have mp : 0 < 9^l*(531441*8^d) := by positivity
      have em : 27*(9^l*(531441*8^(n-l)))-7 = 8*(27*(9^l*(531441*8^d)))-7 := by
        rw [hd, pow_succ, show 27*(9^l*(531441*(8^d*8))) = 8*(27*(9^l*(531441*8^d))) by ring]
      rw [em]
      change 27*A-1 ≠ shortcutStep (shortcutStep (8*(27*(9^l*(531441*8^d)))-7))
      rw [(lap (27*(9^l*(531441*8^d))) (by omega)).1,
        (lap (27*(9^l*(531441*8^d))) (by omega)).2.1]
      omega

/-- The old common-clock classifier rejects every member of the cofinal Paid family. -/
theorem accepted_false (t : ℕ) : Accepted (2^(768+6*t) - 2147958) = false := by
  have hpow : 2^(768+6*t) = 4398046511104 * 8^(242+2*t) := by
    rw [show 768+6*t = 42+3*(242+2*t) by ring, pow_add, pow_mul]; norm_num
  rw [hpow]
  have u8 : 8 ≤ 8^(242+2*t) := by
    calc (8:ℕ) = 8^1 := by norm_num
      _ ≤ 8^(242+2*t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have cpos : 4398046511104 * 8^(242+2*t) - 2147958 ≠ 0 := by omega
  have top : (2:ℕ)^(42+3*(242+2*t)) = 4398046511104 * 8^(242+2*t) := by
    rw [pow_add, pow_mul]; norm_num
  have logb : (4398046511104 * 8^(242+2*t) - 2147958).log2 < 42+3*(242+2*t) := by
    apply (Nat.log2_lt cpos).mpr
    rw [top]; omega
  have horizon (j : ℕ) (hj : j < max 768 (4398046511104 * 8^(242+2*t) - 2147958).log2 + 1) :
      j ≤ 42+3*(242+2*t) := by
    have := max_le (show 768 ≤ 42+3*(242+2*t) by omega) logb.le
    omega
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases Bool.or_eq_true_iff.mp ok with affordable|hit
  · obtain ⟨j,mem,price⟩ := List.any_eq_true.mp affordable
    have hj := horizon j (List.mem_range.mp mem)
    obtain ⟨big,_,_⟩ := key (242+2*t) j _ rfl (by omega) hj
    have data := of_decide_eq_true price
    exact (Nat.not_lt_of_ge big) data.2.2.1
  · obtain ⟨j,mem,contactHit⟩ := List.any_eq_true.mp hit
    have hj := horizon j (List.mem_range.mp mem)
    obtain ⟨_,two,ne⟩ := key (242+2*t) j _ rfl (by omega) hj
    rcases of_decide_eq_true contactHit with e|⟨e,_⟩|⟨e,_⟩
    · exact ne e
    · omega
    · omega

/-- The strict improvement: every member is Paid and not Accepted, on the even-index half. -/
theorem strict (t : ℕ) :
    (2^(768+6*t) - 2147958) % 288 = 10 ∧
    EvenCallbackSizeRecursion.Paid (2^(768+6*t) - 2147958) = true ∧
    Accepted (2^(768+6*t) - 2147958) = false :=
  ⟨(EvenCallbackSizeRecursion.family_paid t).1, (EvenCallbackSizeRecursion.family_paid t).2,
    accepted_false t⟩

#print axioms low_run
#print axioms up_run
#print axioms key
#print axioms accepted_false
#print axioms strict
end CollatzConjecture.EvenCallbackStrictFamily
