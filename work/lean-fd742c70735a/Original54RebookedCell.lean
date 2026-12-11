import Collatz.Community.Ledger.Original54CrossedRank

/-! The first exact intersection of an Original54 crossed book cell with
both Rebooked legacy-helper footprints. The common rank price premises
are explicit so this module can be checked before the Rebooked adapter. -/

namespace CollatzConjecture.Original54RebookedCell
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open TriplingNineStackedThree
open private live224 from Collatz.Community.Ledger.Row224FourHeights

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

abbrev cell : Fin 36 := 9
abbrev address (z : ℕ) := 1256078 + 1417176*z
abbrev caller (z : ℕ) := Original54Crossed.B cell (address z)
abbrev helper (z : ℕ) := Original54Crossed.D cell (address z)
abbrev callerIndex (z : ℕ) := 164636744294 + 185752092672*z

theorem caller_shape (z : ℕ) : caller z = 47415382356754 + 53496602689536*z := by
  change 25539346 + 37748736*(1256078+1417176*z) = _
  omega

theorem helper_shape (z : ℕ) : helper z = 40006728863506 + 45137758519296*z := by
  change 21548818 + 31850496*(1256078+1417176*z) = _
  omega

theorem caller_index (z : ℕ) : caller z = 82+288*callerIndex z := by
  rw [caller_shape]
  change _ = 82+288*(164636744294+185752092672*z)
  omega

theorem residues (z : ℕ) : caller z % 576 = 82 ∧ helper z % 576 = 82 ∧
    caller z % 6530347008 = 11593425682 % 6530347008 ∧
    helper z % 84934656 = 127717138 % 84934656 ∧ callerIndex z % 512 = 102 := by
  rw [caller_shape,helper_shape]
  change _ ∧ _ ∧ _ ∧ _ ∧ (164636744294+185752092672*z)%512=102
  omega

theorem forms_live (z : ℕ) : Live (caller z) ∧ Live (helper z) := by
  obtain ⟨a,b,_,_,_⟩ := residues z
  have fa : caller z = 82 + 576*(caller z/576) := by omega
  have fb : helper z = 82 + 576*(helper z/576) := by omega
  exact ⟨fa.symm ▸ Original54HeightOneRank.live _, fb.symm ▸ Original54HeightOneRank.live _⟩

/-- Actual rank descent when the two proved footprint witnesses give the
two low fee identities. This uses the crossed, not the straight, pairing. -/
theorem crossed_at_low {W : ℕ→ℕ} (z : ℕ)
    (callerFee : W (caller z)=2^30*caller z) (helperFee : W (helper z)=2^30*helper z) :
    Original54CrossedRank.Swapped W (caller z) := by
  obtain ⟨up,lo⟩ := Original54Crossed.contacts cell (address z)
  have bp : 0<helper z := by rw [helper_shape];omega
  have unit : helper z%9=1 := by have h := (residues z).2.1;omega
  refine ⟨helper z,_,_,_,_,bp,unit,?_,up,lo⟩
  rw [helperFee,callerFee]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  rw [caller_shape,helper_shape]
  omega

abbrev lane (q : ℕ) := 2^24*(1+q)
def n (q : ℕ) := 54*lane q-332
def w (q : ℕ) := 243*lane q-1430

private theorem n_facts (q : ℕ) : 0<n q ∧ n q%288=244 ∧ n q%1024=692 ∧ n q%64=52 := by
  norm_num [n,lane] <;> omega

private theorem w_facts (q : ℕ) : w q%288=10 ∧ w q%144=10 ∧ n q≤w q := by
  norm_num [n,w,lane] <;> omega

/-- The protected row-224 donor takes grade one at the common rank. -/
theorem n_rank (L M q : ℕ) (price : ℕ→ℕ) :
    ThreeRow314Price.weight L price M (n q) = M*L*n q := by
  obtain ⟨_,row,low,small⟩:=n_facts q
  have live := live224 row (by omega : n q%1024≠20)
  have grade : Row224FourHeights.grade (n q)=1 := by
    unfold Row224FourHeights.grade
    rw [if_neg (by omega : n q%288≠82),if_pos (by omega : n q%64≠20)]
  rw [ThreeRow314Price.at_protected (by rintro ⟨_,hit⟩; omega : ¬(Live (n q) ∧ n q%288=82))]
  change M*ThreeRow224Price.W (fun b => L^Row224FourHeights.grade b) (L^4) (n q) = _
  rw [ThreeRow224Price.at_live live,grade,pow_one,Nat.mul_assoc]

private theorem le_scale {a b k : ℕ} (h : a≤b) (kp : 0<k) : a≤k*b :=
  h.trans (Nat.le_mul_of_pos_left b kp)

private theorem old_w_floor (q : ℕ) : w q ≤ ThreeRow303Closed.weight (w q) := by
  let y := w q
  obtain ⟨r288,r144,_⟩ := w_facts q
  have off : ¬ Bottom y := by
    rintro (a|b|c) <;> omega
  have basic : y ≤ TriplingNineStackedThree.rank y := by
    have tier5 : TriplingNineStackedThree.tier y=5 := by
      unfold TriplingNineStackedThree.tier
      exact if_pos r144
    unfold TriplingNineStackedThree.rank
    rw [tier5]
    split <;> norm_num [TriplingNineStackedThree.weight] <;> omega
  have shared : y ≤ ThreeSharedEndpointRank.W y := by
    unfold ThreeSharedEndpointRank.W
    rw [if_pos (Or.inl off)]
    exact le_scale basic (by decide)
  have four : y ≤ ThreeHeightFourTransferRank.W y := by
    unfold ThreeHeightFourTransferRank.W
    split
    · exact shared
    · exact le_scale shared (by decide)
  have nine : y ≤ ThreeHeightFourNineRank.W y := by
    unfold ThreeHeightFourNineRank.W
    split
    · exact four
    · exact le_scale four (by decide)
  have full : y ≤ ThreeAllRowsDropRank.W y := by
    unfold ThreeAllRowsDropRank.W
    split
    · exact nine
    · exact le_scale nine (by decide)
  have deep : y ≤ ThreeDeepShiftRank.W y := by
    unfold ThreeDeepShiftRank.W
    split
    · exact full
    · exact le_scale full (by decide)
  have seven : y ≤ ThreeCompanionSevenRank.W y := by
    unfold ThreeCompanionSevenRank.W
    split
    · exact deep
    · exact le_scale deep (by decide)
  have six : y ≤ ThreeHeightSixRank.W y := by
    unfold ThreeHeightSixRank.W
    split
    · exact seven
    · exact le_scale seven (by decide)
  have step : 0<ThreeLowPairRank.factor ThreeRow303Closed.budget y := by
    unfold ThreeLowPairRank.factor
    split_ifs <;> (try unfold ThreeLowPairRank.step) <;> positivity
  change y ≤ ThreeLowPairRank.factor ThreeRow303Closed.budget y * ThreeHeightSixRank.W y
  exact le_scale six step

/-- The crossed relay also lies above n in the protected tariff. -/
theorem n_le_w_rank (L M q : ℕ) (price : ℕ→ℕ) (pos : 0<L) :
    ThreeRow314Price.weight L price M (n q) ≤ ThreeRow314Price.weight L price M (w q) := by
  obtain ⟨row,_,sizes⟩:=w_facts q
  have off : ¬ Live (w q) := by
    rintro ⟨_,a|a⟩ <;> omega
  rw [n_rank, ThreeRow314Price.at_protected (fun h => off h.1)]
  change M*L*n q ≤ M*ThreeRow224Price.W (fun b => L^Row224FourHeights.grade b) (L^4) (w q)
  unfold ThreeRow224Price.W
  rw [if_neg off, Nat.mul_assoc]
  apply Nat.mul_le_mul_left M
  have power : L ≤ L^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤4)
  exact Nat.mul_le_mul power (sizes.trans (old_w_floor q))

/-- Every caller with at most the kept companion-five coefficient faces this
necessary size for either protected donor. -/
theorem protected_too_dear {L M B q : ℕ} {price : ℕ→ℕ}
    (large : 2^77 < L) (scale : 2^807 ≤ M)
    (spent : ThreeRow314Price.weight L price M B ≤ 2^94*B) (size : B ≤ 2^790*n q) :
    ¬ ThreeRow314Price.weight L price M (n q) < ThreeRow314Price.weight L price M B ∧
    ¬ ThreeRow314Price.weight L price M (w q) < ThreeRow314Price.weight L price M B := by
  have ml : (2:ℕ)^884 < M*L := calc
    (2:ℕ)^884 = 2^807 * 2^77 := by rw [←pow_add]
    _ ≤ M*2^77 := Nat.mul_le_mul_right _ scale
    _ < M*L := Nat.mul_lt_mul_of_pos_left large ((Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le scale)
  have sizeW : ThreeRow314Price.weight L price M B < ThreeRow314Price.weight L price M (n q) := by
    rw [n_rank]
    calc
      ThreeRow314Price.weight L price M B ≤ 2^94*B := spent
      _ ≤ 2^94*(2^790*n q) := Nat.mul_le_mul_left _ size
      _ = 2^884*n q := by rw [←Nat.mul_assoc,←pow_add]
      _ < M*L*n q := Nat.mul_lt_mul_of_pos_right ml (n_facts q).1
  exact ⟨not_lt_of_ge sizeW.le, not_lt_of_ge (sizeW.le.trans (n_le_w_rank L M q price ((Nat.pow_pos (by decide : 0 < (2:ℕ))).trans large)))⟩

#print axioms caller_index
#print axioms residues
#print axioms crossed_at_low
#print axioms n_rank
#print axioms n_le_w_rank
#print axioms protected_too_dear
end CollatzConjecture.Original54RebookedCell
