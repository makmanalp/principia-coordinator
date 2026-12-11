import Collatz.Community.Ledger.ThreeRow314Price
import Collatz.Community.Ledger.OriginalPaidRayResidual
import Collatz.Community.Ledger.Row224FourHeights
import Collatz.Community.Ledger.ThreeRow314StoppedArms

namespace CollatzConjecture.Row314SeedContraction

open TriplingNineStackedThree ThreeGradeLadder ThreeOriginalPrices
open ThreeLowPairRank (Q)
open OriginalPaidRayResidual (Merged)
open private callback_of_merged not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 16384

abbrev parent (h : ℕ) := 82 + 288*h

/-- Both ends of this time interval visit the same point of the shortcut orbit. -/
def Loop (j k o b : ℕ) : Prop :=
  shortcutStep^[j+k] b = shortcutStep^[j] b ∧ oddc (j+k) b = oddc j b + o

instance (j k o b : ℕ) : Decidable (Loop j k o b) := by unfold Loop; infer_instance

theorem transport_arm {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j k o b : ℕ} (loop : Loop j k o b) (t : ℕ) :
    P (b+2^(j+k)*t) ↔ P (b+2^j*(3^o*t)) := by
  have far := affine_run inv (j+k) b t
  have near := affine_run inv j b (3^o*t)
  rw [loop.1,loop.2] at far
  have slope : 3^(oddc j b + o)*t = 3^(oddc j b)*(3^o*t) := by
    rw [pow_add,Nat.mul_assoc]
  rw [slope] at far
  exact far.trans near.symm

theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j k o b : ℕ} (bp : 0<b) (lo : Loop j k o b) (hi : Loop j k o (9*b-1))
    (t : ℕ) : Q P (b+2^(j+k)*t) ↔ Q P (b+2^j*(3^o*t)) := by
  have left := transport_arm inv lo t
  have right := transport_arm inv hi (9*t)
  have reb (p : ℕ) : 9*b-1 + 9*p = 9*(b+p)-1 := by omega
  rw [show 2^(j+k)*(9*t)=9*(2^(j+k)*t) by ring,reb,
      show 2^j*(3^o*(9*t))=9*(2^j*(3^o*t)) by ring,reb] at right
  exact iff_congr left right

/-- A binary cylinder and a repeated return on both seed arms give a single
helper. Its price is compared with its actual caller at the selected rank. -/
def Contracted (W : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ a j k o t : ℕ, h=a+2^(j+k)*t ∧ Loop j k o (parent a) ∧
    Loop j k o (9*parent a-1) ∧ W (parent (a+2^j*(3^o*t))) < W (parent h)

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {h : ℕ} (hit : Contracted W h)
    (below : TriplingAgreementBelowWith W P (parent h)) : Q P (parent h) := by
  obtain ⟨a,j,k,o,t,rfl,lo,hi,price⟩ := hit
  have loc := below (parent (a+2^j*(3^o*t))) (by unfold parent; omega)
    (by unfold parent; omega) price
  have move := transport inv (by unfold parent; omega) lo hi (288*t)
  rw [show parent a+2^(j+k)*(288*t)=parent (a+2^(j+k)*t) by unfold parent; ring,
      show parent a+2^j*(3^o*(288*t))=parent (a+2^j*(3^o*t)) by unfold parent; ring] at move
  exact move.mpr loc

def Live314 (h : ℕ) : Prop :=
  ¬ (2^6 ∣ 46+162*h ∨ 2^7 ∣ 56+216*h ∨
    ∃ g w : ℕ, 3*(parent h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)

theorem cut_at_rank {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) :
    (∀ h, Live314 h → TriplingAgreementBelowWith W P (parent h) → Q P (parent h)) ↔
    (∀ h, Live314 h → ¬ Merged (parent h) → ¬ Contracted W h →
        TriplingAgreementBelowWith W P (parent h) → Q P (parent h)) := by
  constructor
  · intro all h live _ _ below
    exact all h live below
  · intro rem h live below
    by_cases merged : Merged (parent h)
    · exact callback_of_merged inv merged
    by_cases hit : Contracted W h
    · exact pay inv hit below
    · exact rem h live merged hit below

def Residual (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (Row224FourHeights.weight L) P (244+576*t) →
      Q P (244+576*t)) ∧
  (∀ h, Live314 h → ¬ Merged (parent h) → ¬ Contracted (Row224FourHeights.weight L) h →
      TriplingAgreementBelowWith (Row224FourHeights.weight L) P (parent h) → Q P (parent h))

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row224FourHeights.Remaining L P ↔ Residual L P := by
  exact and_congr_right fun _ => cut_at_rank inv (Row224FourHeights.weight L)

theorem open_steps_iff {L : ℕ} (big : 2^30<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Residual L ReachesOne :=
  (Row224FourHeights.open_steps_iff_remaining big).trans (remaining_iff invariant L)

private theorem at_live {h : ℕ} (scope : Live314 h) : ThreeRow224Price.Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h,rfl,scope⟩),Or.inr (by unfold parent; omega)⟩

theorem buy_smaller {a c L : ℕ} (lp : 0<L) (bl : Live314 a) (cl : Live314 c) (small : c<a) :
    Row224FourHeights.weight L (parent c) < Row224FourHeights.weight L (parent a) := by
  apply Row224FourHeights.same_grade lp (at_live bl) (at_live cl)
  · have ar : parent a % 288=82 := by unfold parent; omega
    have cr : parent c % 288=82 := by unfold parent; omega
    simp [Row224FourHeights.grade,ar,cr]
  · unfold parent
    omega

/-- This one congruence suffices for the old guard for every member of both rays. -/
private theorem live41 {h : ℕ} (r : h%131072=41) : Live314 h := by
  rintro (own|comp|⟨g,w,eq,_⟩)
  · norm_num at own
    omega
  · norm_num at comp
    omega
  · have dvd : (4194304:ℕ) ∣ 4^(g+11)*w := by
      apply dvd_mul_of_dvd_left _ w
      change (4:ℕ)^11 ∣ 4^(g+11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z,hz⟩ := dvd
    rw [hz] at eq
    unfold parent at eq
    omega

/-- A complete punctured cylinder of height five is purchased from a strictly
smaller caller at the same grade. The auxiliary's displacement is 3/4 of the caller's. -/
theorem ray41 {L : ℕ} (pos : 0<L) (t : ℕ) (tp : 0<t) :
    Contracted (Row224FourHeights.weight L) (41+2^40*t) := by
  refine ⟨41,38,2,1,t,rfl,by decide +kernel,by decide +kernel,?_⟩
  apply buy_smaller pos
  · apply live41
    norm_num <;> omega
  · apply live41
    norm_num <;> omega
  · norm_num <;> omega

theorem centre41 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P (parent 41) := by
  have left := affine_run inv 38 (parent 41) 0
  have right := affine_run inv 38 (9*parent 41-1) 0
  simp only [Nat.mul_zero,Nat.add_zero] at left right
  rw [show shortcutStep^[38] (parent 41)=1 by decide +kernel] at left
  rw [show shortcutStep^[38] (9*parent 41-1)=2 by decide +kernel] at right
  exact (left.trans (by simpa only [show shortcutStep 1 = 2 by decide] using inv 1 : P 1 ↔ P 2)).trans right.symm

/-- The centre uses its own finite orbit, and every positive displacement uses descent. -/
theorem ray41_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (pos : 0<L) (t : ℕ)
    (below : TriplingAgreementBelowWith (Row224FourHeights.weight L) P (parent (41+2^40*t))) :
    Q P (parent (41+2^40*t)) := by
  rcases Nat.eq_zero_or_pos t with rfl | tp
  · exact centre41 inv
  · exact pay inv (ray41 pos t tp) below

/-- Physical parents with no equal-clock merger can nevertheless make this purchase. -/
theorem strict_witness {L : ℕ} (pos : 0<L) :
    Live314 (41+2^41) ∧ ¬ Merged (parent (41+2^41)) ∧
      Contracted (Row224FourHeights.weight L) (41+2^41) := by
  refine ⟨live41 (by decide),?_,?_⟩
  · apply not_merged_of_phases (s:=264)
    exact Or.inl (by decide +kernel)
  · exact ray41 pos 2 (by decide)

#print axioms transport
#print axioms pay
#print axioms open_steps_iff
#print axioms ray41_pay
#print axioms strict_witness
end CollatzConjecture.Row314SeedContraction
