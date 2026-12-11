import Collatz.Community.Ledger.RebookedCrossedCuts
import Collatz.Community.Ledger.Original54CrossedRank
namespace CollatzConjecture.RebookedCrossedOrder
open ThreeRow224Price (Live)
open RebookedCrossedCuts (b d h z)
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1600

theorem raised_live (t : ℕ) : Live (1522+2304*t) := by
  refine ⟨Or.inr (Or.inr ⟨5+8*t,by ring,?_⟩),Or.inr (by omega)⟩
  rintro (⟨v,eq⟩|⟨v,eq⟩|⟨g,w,eq,_⟩)
  · omega
  · omega
  · have dv : 256∣4^(g+11)*w := dvd_mul_of_dvd_left
        (by exact (show (4:ℕ)^4∣4^(g+11) from Nat.pow_dvd_pow 4 (by omega))) _
    omega

theorem raised_class (t : ℕ) : Row314OwnThreeFourFive.Raised (1522+2304*t) := by
  exact Or.inl (by omega)

theorem no_global_order {B : ℕ} (L M : ℕ) (p : ℕ→ℕ)
    (live : Live B) (row : B%288=82) (big : 4608≤B)
    (cap : p B≤2^94) (dear : ∀ t,2^640≤p (1522+2304*t)) :
    ¬∀ c, Live c → c%288=82 → c<B →
      ThreeRow314Price.weight L p M c<ThreeRow314Price.weight L p M B := by
  let t:=(B-1523)/2304
  let c:=1522+2304*t
  have size : c<B ∧ B≤2*c := by dsimp [c,t];omega
  have openC : Live c := raised_live t
  have rowC : c%288=82 := by dsimp [c];omega
  intro ordered
  have lt:=ordered c openC rowC size.1
  rw [ThreeRow314Price.at_open314 openC rowC,ThreeRow314Price.at_open314 live row] at lt
  have a:=Nat.mul_le_mul_right B cap
  have g:=Nat.mul_le_mul_right c (dear t)
  have w:=Nat.mul_le_mul_left (2^94) size.2
  change 2^640*c≤p c*c at g
  omega

theorem crossed (L M : ℕ) (p : ℕ→ℕ) (t : ℕ)
    (caller : p (b t)=2^30) (helper : p (d t)=2^30) :
    Original54CrossedRank.Swapped (ThreeRow314Price.weight L p M) (b t) := by
  obtain ⟨a,c,_⟩:=RebookedCrossedCuts.source t
  rw [a] at caller ⊢; rw [c] at helper
  apply Original54CrossedRank.weighted
  · rw [caller];decide
  · rw [caller,helper];decide +kernel
#print axioms no_global_order
#print axioms crossed
end CollatzConjecture.RebookedCrossedOrder
