import Collatz.Community.Ledger.Row314CheapOnePage00
import Collatz.Community.Ledger.Row314CheapOnePage01

namespace CollatzConjecture.Row314CheapOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

/-- Certified own-height-one parents, including parents inside the companion-six helper footprint. -/
def Cheap (h : ℕ) : Prop := ∃ t, h=246+486*t ∨ h=26+1458*t ∨ h=96+1458*t ∨ h=134+1458*t ∨ h=152+1458*t ∨ h=174+1458*t ∨ h=180+1458*t ∨ h=228+1458*t ∨ h=262+1458*t ∨ h=340+1458*t ∨ h=370+1458*t ∨ h=424+1458*t ∨ h=436+1458*t ∨ h=440+1458*t ∨ h=444+1458*t ∨ h=512+1458*t ∨ h=518+1458*t ∨ h=714+1458*t ∨ h=826+1458*t ∨ h=1096+1458*t ∨ h=1200+1458*t ∨ h=1306+1458*t ∨ h=1312+1458*t

theorem cheap_paid {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (covered : Cheap h) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith (weight G L) P (82+288*h)) :
    Q P (82+288*h) := by
  rcases covered with ⟨t,h⟩
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have e : 82+288*(246+486*t)=70930+139968*t := by omega
    rw [e] at live below ⊢
    exact ray243_123 inv t live below
  · have e : 82+288*(26+1458*t)=7570+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_13 inv t live below
  · have e : 82+288*(96+1458*t)=27730+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_48 inv t live below
  · have e : 82+288*(134+1458*t)=38674+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_67 inv t live below
  · have e : 82+288*(152+1458*t)=43858+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_76 inv t live below
  · have e : 82+288*(174+1458*t)=50194+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_87 inv t live below
  · have e : 82+288*(180+1458*t)=51922+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_90 inv t live below
  · have e : 82+288*(228+1458*t)=65746+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_114 inv t live below
  · have e : 82+288*(262+1458*t)=75538+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_131 inv t live below
  · have e : 82+288*(340+1458*t)=98002+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_170 inv t live below
  · have e : 82+288*(370+1458*t)=106642+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_185 inv t live below
  · have e : 82+288*(424+1458*t)=122194+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_212 inv t live below
  · have e : 82+288*(436+1458*t)=125650+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_218 inv t live below
  · have e : 82+288*(440+1458*t)=126802+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_220 inv t live below
  · have e : 82+288*(444+1458*t)=127954+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_222 inv t live below
  · have e : 82+288*(512+1458*t)=147538+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_256 inv t live below
  · have e : 82+288*(518+1458*t)=149266+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_259 inv t live below
  · have e : 82+288*(714+1458*t)=205714+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_357 inv t live below
  · have e : 82+288*(826+1458*t)=237970+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_413 inv t live below
  · have e : 82+288*(1096+1458*t)=315730+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_548 inv t live below
  · have e : 82+288*(1200+1458*t)=345682+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_600 inv t live below
  · have e : 82+288*(1306+1458*t)=376210+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_653 inv t live below
  · have e : 82+288*(1312+1458*t)=377938+419904*t := by omega
    rw [e] at live below ⊢
    exact ray729_656 inv t live below

#print axioms cheap_paid
end CollatzConjecture.Row314CheapOne
