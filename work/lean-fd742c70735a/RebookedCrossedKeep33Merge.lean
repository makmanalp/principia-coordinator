import Collatz.Community.Ledger.Original54Crossed
import Collatz.Community.Ledger.Row314CompFiveSmallerPair

namespace CollatzConjecture.RebookedCrossedKeep33Merge
open Function
open private join from Collatz.Community.Ledger.Row314CompFiveSmallerPair

def parameter (r : ℕ) := 47691926+80621568*r

abbrev caller (r : ℕ) := Original54Crossed.B 33 (parameter r)
abbrev helper (r : ℕ) := Original54Crossed.D 33 (parameter r)

theorem caller_row (r : ℕ) :
    caller r = 82+288*(52437827718649795311+88644351465533472768*r) := by
  change 152817770515762+316659348799488*(47691926+80621568*r) = _
  omega

theorem helper_meets (r : ℕ) :
    shortcutStep^[41] (helper r) = shortcutStep^[41] (9*helper r-1) := by
  have a : helper r = 4535744075622878559634+7667519984894950244352*r := by
    change 45897097428370+95105071448064*(47691926+80621568*r) = _
    omega
  have b : 9*helper r-1 = 40821696680605907036705+69007679864054552199168*r := by rw [a]; omega
  rw [b,a]
  exact join (i:=41) (j:=41) (u:=3486784401) (v:=31381059609) r
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem caller_meets (r : ℕ) :
    shortcutStep^[57] (caller r) = shortcutStep^[57] (9*caller r-1) := by
  obtain ⟨high,low⟩ := Original54Crossed.contacts 33 (parameter r)
  change shortcutStep^[33] (9*caller r-1)=shortcutStep^[17] (helper r) at high
  change shortcutStep^[45] (caller r)=shortcutStep^[29] (9*helper r-1) at low
  have H := congrArg (shortcutStep^[24]) high
  have L := congrArg (shortcutStep^[12]) low
  simp only [←iterate_add_apply] at H L
  exact L.trans ((helper_meets r).symm.trans H.symm)

theorem paid (W : ℕ → ℕ) (r : ℕ) :
    Row314CommonRank.Paid W (52437827718649795311+88644351465533472768*r) := by
  exact Or.inl ⟨57,by simpa only [caller_row] using caller_meets r⟩

#print axioms helper_meets
#print axioms paid
end CollatzConjecture.RebookedCrossedKeep33Merge
