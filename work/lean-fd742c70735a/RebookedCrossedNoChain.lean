import Collatz.Community.Ledger.Original54Crossed
namespace CollatzConjecture.RebookedCrossedNoChain
open Original54Crossed
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

def m (i j : Fin 36) := ((cell i).ds.gcd (cell j).bs).gcd 32768

private theorem table : ∀ i j : Fin 36, (cell i).d%m i j ≠ (cell j).b%m i j := by decide +kernel

theorem no_chain (i j : Fin 36) (s t : ℕ) : D i s%32768 ≠ B j t%32768 := by
  intro h
  have e:=(show D i s ≡ B j t [MOD 32768] from h).of_dvd (Nat.gcd_dvd_right _ _ : m i j∣32768)
  have left : (cell i).ds %m i j=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have right : (cell j).bs %m i j=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  apply table i j
  change (D i s)%m i j=(B j t)%m i j at e
  simpa only [D,B,Nat.add_mod,Nat.mul_mod,left,right,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using e

#print axioms no_chain
end CollatzConjecture.RebookedCrossedNoChain
