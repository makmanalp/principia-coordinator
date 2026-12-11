import Collatz.Ledger.OddMergerObstruction
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.TriplingSparseLowerLabel
open Function
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private abbrev center : ℕ := 2238751517804868842048474

private theorem early_table : ∀ i : Fin 81,
    center ≤ 196609*shortcutStep^[i.val] center ∧
    2^81 ≤ 196609*shortcutSlope i.val center*2^(81-i.val) := by decide +kernel

theorem first_label (B t : ℕ) (shape : 27*B+2=16*t) (tower : 2^77 ∣ t) :
    196609*shortcutStep^[81] B < B ∧ ∀ i<81, B ≤ 196609*shortcutStep^[i] B := by
  obtain ⟨z,hz⟩ := tower
  have rem : Nat.ModEq (2^81) (27*B) (27*center) := by
    apply Nat.ModEq.add_right_cancel' 2
    have d : 2^81 ∣ 27*B+2 := ⟨z,by rw [shape,hz,←mul_assoc]; rfl⟩
    exact d.modEq_zero_nat.trans (by decide : Nat.ModEq (2^81) 0 (27*center+2))
  have h := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd (2^81) 27=1) rem
  change B%2^81=center%2^81 at h
  have ch : center%2^81=center := by decide
  rw [ch] at h
  let k := B/2^81
  have form : B=center+2^81*k := by
    exact (Nat.mod_add_div B (2^81)).symm.trans (congrArg (fun x : ℕ => x+2^81*k) h)
  constructor
  · rw [form,shortcutIterate_add_pow]
    have a : shortcutStep^[81] center=11257097647274934076 := by decide +kernel
    have b : shortcutSlope 81 center=3^40 := by decide +kernel
    rw [a,b,mul_add,←mul_assoc]; exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right k (by decide))
  · intro i hi
    have fact := early_table ⟨i,hi⟩
    change center ≤ 196609*shortcutStep^[i] center ∧ 2^81 ≤ 196609*shortcutSlope i center*2^(81-i) at fact
    have split : 2^81*k=2^i*(2^(81-i)*k) := by rw [←mul_assoc,←pow_add]; congr 2; omega
    rw [form,split,shortcutIterate_add_pow,←split]
    have cmp := Nat.mul_le_mul_right k fact.2
    rw [Nat.mul_add]
    simpa only [Nat.mul_assoc] using Nat.add_le_add fact.1 cmp

end CollatzConjecture.TriplingSparseLowerLabel
