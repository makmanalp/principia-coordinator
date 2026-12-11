import Collatz.Community.Ledger.TwoHelperCatalog
namespace CollatzConjecture.Cell28UnitPivot
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def t (q : ℕ) := 39+128*q
def b (q : ℕ) := TwoHelperCatalog.B 4 (t q)
def h (q : ℕ) := 33370856249069273284+109418989131512359209*q

theorem contacts (q : ℕ) :
    shortcutStep^[52] (b q)=h q ∧ shortcutStep^[52] (9*b q-1)=9*h q-1 := by
  let B0 := 19051242651603663922+504857282956046106624*39
  let BS := 504857282956046106624*128
  let H0 := 33370856249069273284
  let HS := 109418989131512359209
  have bq : b q=B0+BS*q := by
    change 19051242651603663922+504857282956046106624*t q=B0+BS*q
    unfold B0 BS t;omega
  have hq : h q=H0+HS*q := rfl
  have x : pair 52 0 B0 H0 BS HS := by decide +kernel
  have y : pair 52 0 (9*B0-1) (9*H0-1) (9*BS) (9*HS) := by decide +kernel
  constructor
  · rw [bq,hq]; exact lift x q
  have form (a s : ℕ) (ha : 0<a) : 9*(a+s*q)-1=(9*a-1)+(9*s)*q := by
    rw [Nat.mul_add,←Nat.mul_assoc];omega
  rw [bq,hq,form _ _ (by decide),form _ _ (by decide)]
  exact lift y q

theorem equivalence {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ) :
    (P (b q)↔P (9*b q-1)) ↔ (P (h q)↔P (9*h q-1)) := by
  obtain ⟨lo,hi⟩:=contacts q
  have a:=OriginalGate54Contacts.labels inv 52 (b q)
  have c:=OriginalGate54Contacts.labels inv 52 (9*b q-1)
  rw [lo] at a
  rw [hi] at c
  exact ⟨fun g=>a.symm.trans (g.trans c),fun g=>a.trans (g.trans c.symm)⟩

theorem geometry (q : ℕ) : 0<h q ∧ h q%9=1 ∧ 590*h q<b q := by
  change _ ∧ _ ∧ 590*h q < 19051242651603663922+504857282956046106624*t q
  unfold h t;omega

theorem buy {W : ℕ→ℕ} {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (cheap : W (h q)<W (b q)) (below : TriplingAgreementBelowWith W P (b q)) : P (b q)↔P (9*b q-1) := by
  exact (equivalence inv q).mpr (below _ (geometry q).1 (geometry q).2.1 cheap)

def p (v : ℕ) := 4021438+4194304*v
theorem floor_ray (v : ℕ) : t (p v)=514744103+536870912*v ∧
    h (p v)=440021714185907047861995826+458936503790258814279745536*v ∧
    h (p v)%339738624=831932722%339738624 ∧ h (p v)%2304=2098 ∧ h (p v)%9437184≠6010930 := by
  unfold t h p;omega

#print axioms contacts
#print axioms equivalence
#print axioms buy
#print axioms floor_ray
end CollatzConjecture.Cell28UnitPivot
