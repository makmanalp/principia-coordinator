import Collatz.Community.Ledger.Profile214GapThreeTower
import Collatz.Community.Ledger.TriplingFullHorizonProgression

/-! The F6 affine family transfers both arms through one cheaper
original sparse helper. `meetings` states the upper meeting at the clocks
`h+25` (helper) and `h+13` (parent), with `h` the dyadic height of `mass j`;
this dependence on the input is not needed: for every `j` the arms already meet
at the fixed clocks `T^4 B = T^16 C = 512 mass j - 2` and
`T^13 (9B-1) = T^25 (9C-1) = 243 mass j - 1` (`Profile214GapThreeF6Fixed.fixed_meetings`,
part lean-e0feedbeb425). So the mechanism here is a bounded-clock helper transfer.
The unbounded quantity in `cofinal_joint_sparse` is the dyadic height `h`, not a clock. -/
namespace CollatzConjecture.Profile214GapThreeF6

open Function
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests (Q rank rank_at_sparse)
open OriginalSparseFirstFailure (Sparse)
open AdjacentMergeRow18717 (odd_run)

abbrev mass (j : ℕ) : ℕ := 112019+177147*j
abbrev parent (j : ℕ) : ℕ := 305886538+483729408*j
abbrev helper (j : ℕ) : ℕ := 190963450+301989888*j
private abbrev index (j : ℕ) : ℕ := 2124212+3359232*j

theorem parent_shape (j : ℕ) : parent j=10+144*index j := by
  dsimp [parent,index]
  omega

theorem parent_mass (j : ℕ) : 3*parent j=8192*mass j-34 := by
  dsimp [parent,mass]
  omega

theorem helper_admission (j : ℕ) : 0 < helper j ∧ helper j%144=10 ∧ helper j < parent j := by
  dsimp [helper,parent]
  omega

theorem phase_of_mass {j h w : ℕ} (phase : mass j=2^h*w) :
    4+27*index j=2^(h+9)*w := by
  have linear : 4+27*index j=512*mass j := by dsimp [index,mass]; omega
  rw [linear,phase,pow_add]
  ring

theorem lower_helper (j : ℕ) : shortcutStep^[16] (helper j)=512*mass j-2 := by
  have shape : helper j=190963450+2^16*(4608*j) := by dsimp [helper]; omega
  rw [shape,shortcutIterate_add_pow,
    show shortcutStep^[16] 190963450=57353726 by decide +kernel,
    show shortcutSlope 16 190963450=19683 by decide +kernel]
  dsimp [mass]
  omega

theorem lower_parent (j : ℕ) : shortcutStep^[4] (parent j)=512*mass j-2 := by
  rw [parent_shape]
  change shortcutStep^[4] (Profile214GapThreeTower.parent (index j))=_
  rw [Profile214GapThreeTower.parent_four]
  dsimp [mass,index]
  omega

theorem upper_helper (j : ℕ) : shortcutStep^[23] (9*helper j-1)=108*mass j-1 := by
  have shape : 9*helper j-1=1718671049+2^23*(324*j) := by dsimp [helper]; omega
  rw [shape,shortcutIterate_add_pow,
    show shortcutStep^[23] 1718671049=12098051 by decide +kernel,
    show shortcutSlope 23 1718671049=59049 by decide +kernel]
  dsimp [mass]
  omega

theorem upper_tail {j h w : ℕ} (phase : mass j=2^h*w) :
    shortcutStep^[h+2] (108*mass j-1)=3^(h+5)*w-1 := by
  have wp : 0 < w := by
    by_contra! nonpos
    simp [show w=0 by omega,mass] at phase
  have shape : 108*mass j=2^(h+2)*(27*w) := by rw [phase,pow_add]; ring
  rw [shape,odd_run _ _ (by omega),
    show 3^(h+2)*(27*w)=3^(h+5)*w by rw [pow_add,pow_add]; ring]

theorem upper_parent {j h w : ℕ} (phase : mass j=2^h*w) :
    shortcutStep^[h+13] (9*parent j-1)=3^(h+5)*w-1 := by
  rw [parent_shape]
  simpa only [Nat.add_comm 13 h] using (Profile214GapThreeTower.exits (phase_of_mass phase)).2

/-- Both of the original arms have an ordinary common iterate with their
corresponding helper arm, at the stated clocks. -/
theorem meetings {j h w : ℕ} (phase : mass j=2^h*w) :
    shortcutStep^[16] (helper j)=shortcutStep^[4] (parent j) ∧
    shortcutStep^[h+25] (9*helper j-1)=shortcutStep^[h+13] (9*parent j-1) := by
  constructor
  · rw [lower_helper,lower_parent]
  · rw [show h+25=(h+2)+23 by omega,iterate_add_apply,upper_helper,
      upper_tail phase,upper_parent phase]

theorem callback_iff_helper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    Q P (parent j) ↔ Q P (helper j) := by
  have positive : 0 < mass j := by dsimp [mass]; omega
  obtain ⟨h,w,_,phase⟩ := Nat.exists_eq_two_pow_mul_odd positive.ne'
  obtain ⟨lower,upper⟩ := meetings phase
  have l := label_iterate hp 16 (helper j)
  have r := label_iterate hp (h+25) (9*helper j-1)
  rw [lower] at l
  rw [upper] at r
  have low : P (parent j) ↔ P (helper j) := (label_iterate hp 4 _).trans l.symm
  have high : P (9*parent j-1) ↔ P (9*helper j-1) :=
    (label_iterate hp (h+13) _).trans r.symm
  exact ⟨fun cb => low.symm.trans (cb.trans high),fun cb => low.trans (cb.trans high.symm)⟩

/-- Only the helper's actual sparse membership is needed for this
payment. The parent retains its own literal original price. -/
theorem callback_of_sparse_helper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) (sC : Sparse (helper j))
    (below : TriplingAgreementBelowWith V P (parent j)) : Q P (parent j) := by
  obtain ⟨pos,profile,small⟩ := helper_admission j
  have admit : helper j%9=1 := by omega
  have rankC : V (helper j)=helper j := rank_at_sparse sC
  have rankB : parent j ≤ V (parent j) := by
    unfold V rank
    split_ifs <;> omega
  have paid : V (helper j) < V (parent j) := by rw [rankC]; exact small.trans_le rankB
  exact (callback_iff_helper hp j).mpr (below _ pos admit paid)


section JointSupport

open TriplingMersenneSupport (S paperRequests initialRequests chunks)
open TriplingOneFamilySparseRequests (RequestRay source drops sparse_of_request)
open FullHorizonOccupancy (Live bounded_odd_lift exists_odd_tail_length
  full_horizon_of_odd_tail prefix_no_drop)

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

private abbrev jointIndex (v : ℕ) : ℕ := 340+729*v
private abbrev sourceB (v : ℕ) : ℕ := 15447551743+33059881728*v
private abbrev sourceC (v : ℕ) : ℕ := 10159755591+21743271936*v
private abbrev requestB : RequestRay := ⟨12799,6912,136522,73728⟩
private abbrev requestC : RequestRay := ⟨69447,41472,703162,419904⟩

private theorem requestB_mem : requestB∈paperRequests := by
  change requestB∈initialRequests ++ chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
  exact List.mem_append.mpr (Or.inl (by decide +kernel))

private theorem requestC_mem : requestC∈paperRequests := by
  change requestC∈initialRequests ++ chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  have ix : 0 < chunks.length := by decide +kernel
  refine ⟨chunks[0]!,?_ ,?_⟩
  · rw [getElem!_pos chunks 0 ix]
    exact List.getElem_mem ix
  · have entry :
        (OneFamilyPaperRequestBounds.decodeChunk (chunks[0]!))[20]?=some requestC := by
      decide +kernel
    exact List.mem_of_getElem? entry

private theorem B_occurrence (v : ℕ) :
    TriplingOneFamilySparseRequests.parent requestB (2234887+4782969*v)=parent (jointIndex v) ∧
    source requestB (2234887+4782969*v)=sourceB v := by
  dsimp [TriplingOneFamilySparseRequests.parent,source,parent,jointIndex,requestB,sourceB]
  constructor <;> omega

private theorem C_occurrence (v : ℕ) :
    TriplingOneFamilySparseRequests.parent requestC (244977+524288*v)=helper (jointIndex v) ∧
    source requestC (244977+524288*v)=sourceC v := by
  dsimp [TriplingOneFamilySparseRequests.parent,source,helper,jointIndex,requestC,sourceC]
  constructor <;> omega

private theorem C_to_B (v : ℕ) : shortcutStep^[20] (sourceC v)=sourceB v := by
  have split : sourceC v=10159755591+2^20*(20736*v) := by dsimp [sourceC]; omega
  rw [split,shortcutIterate_add_pow,
    show shortcutStep^[20] 10159755591=15447551743 by decide +kernel,
    show shortcutSlope 20 10159755591=1594323 by decide +kernel]
  dsimp [sourceB]
  omega

private theorem B_to_tail (v : ℕ) :
    shortcutStep^[8] (sourceB v)+1=3^8*mass (jointIndex v) := by
  have split : sourceB v=15447551743+2^8*(129140163*v) := by dsimp [sourceB]; omega
  rw [split,shortcutIterate_add_pow,
    show shortcutStep^[8] 15447551743=395903855438 by decide +kernel,
    show shortcutSlope 8 15447551743=6561 by decide +kernel]
  dsimp [mass,jointIndex]
  omega

private theorem live_prefix {N q H v : ℕ}
    (div : 2^H ∣ q) (slopes : ∀ (i : Fin (H+1)), 2^i.val ≤ shortcutSlope i.val N)
    {i : ℕ} (hi : i ≤ H) : N+q*v ≤ shortcutStep^[i] (N+q*v) := by
  have mod : N+q*v ≡ N [MOD q] := by
    change (N+q*v)%q=N%q
    rw [Nat.add_mul_mod_self_left]
  exact prefix_no_drop (mod.of_dvd ((Nat.pow_dvd_pow 2 hi).trans div))
    (slopes ⟨i,by omega⟩)

private theorem B_prefix (v : ℕ) : ∀ i ≤ 8, sourceB v ≤ shortcutStep^[i] (sourceB v) := by
  have slopes : ∀ (i : Fin 9), 2^i.val ≤ shortcutSlope i.val 15447551743 := by
    decide +kernel
  exact fun _ h => live_prefix (by decide : 2^8 ∣ (33059881728:ℕ)) slopes h

private theorem C_prefix (v : ℕ) : ∀ i ≤ 20, sourceC v ≤ shortcutStep^[i] (sourceC v) := by
  have slopes : ∀ (i : Fin 21), 2^i.val ≤ shortcutSlope i.val 10159755591 := by
    decide +kernel
  exact fun _ h => live_prefix (by decide : 2^20 ∣ (21743271936:ℕ)) slopes h

private theorem C_live_of_B_live {v : ℕ} (live : Live (sourceB v)) : Live (sourceC v) := by
  have order : sourceC v ≤ sourceB v := by dsimp [sourceC,sourceB]; omega
  have positive : 0 < sourceC v := by dsimp [sourceC]; omega
  have logs : (sourceC v).log2 ≤ (sourceB v).log2 :=
    (Nat.le_log2 live.1.ne').mpr ((Nat.log2_self_le positive.ne').trans order)
  refine ⟨positive,?_⟩
  intro i hi
  by_cases early : i ≤ 20
  · exact C_prefix v i early
  have room : i-20 ≤ (sourceB v).log2+1 := by omega
  calc
    sourceC v ≤ sourceB v := order
    _ ≤ shortcutStep^[i-20] (sourceB v) := live.2 _ room
    _ = shortcutStep^[i] (sourceC v) := by
      conv_rhs => rw [show i=(i-20)+20 by omega,iterate_add_apply,C_to_B]

private theorem no_drop {n y f : ℕ} (h : ∀ i ≤ f, n ≤ shortcutStep^[i] y) :
    drops n f y=false := by
  induction f generalizing y with
  | zero =>
    have b : n ≤ y := h 0 le_rfl
    have bad : ¬ (0 < y ∧ y < n) := by omega
    simp [drops,bad]
  | succ f ih =>
    have b : n ≤ y := h 0 (Nat.zero_le _)
    have bad : ¬ (0 < y ∧ y < n) := by omega
    have suffix : ∀ i ≤ f, n ≤ shortcutStep^[i] (shortcutStep y) := by
      intro i hi
      rw [←iterate_succ_apply]
      exact h (i+1) (by omega)
    simp [drops,bad,ih suffix]

private theorem binary_length {n : ℕ} (hn : 0 < n) : n.size=n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le hn.ne'))

private theorem both_sparse {v : ℕ} (liveB : Live (sourceB v)) :
    Sparse (parent (jointIndex v)) ∧ Sparse (helper (jointIndex v)) := by
  have liveC := C_live_of_B_live liveB
  have carries {r : RequestRay} {u b x : ℕ} (mem : r∈paperRequests)
      (stride : 0 < r.parentStride)
      (eq : TriplingOneFamilySparseRequests.parent r u=b ∧ source r u=x)
      (profile : b%144=10) (live : Live x) : Sparse b := by
    have alive : drops x x.size x=false := by
      apply no_drop
      rw [binary_length live.1]
      exact live.2
    change S b
    rw [←eq.1]
    exact sparse_of_request mem stride (by rw [eq.1]; exact profile)
      (by rw [eq.2]; exact alive)
  exact ⟨carries requestB_mem (by decide) (B_occurrence v)
    (by rw [parent_shape]; omega) liveB,
    carries requestC_mem (by decide) (C_occurrence v)
      (helper_admission (jointIndex v)).2.1 liveC⟩

private theorem live_with_long_tail (K : ℕ) :
    ∃ L v, K < L ∧ 2^L ≤ v ∧ 2^L ∣ mass (jointIndex v) ∧ Live (sourceB v) := by
  obtain ⟨L,big,growth⟩ := exists_odd_tail_length 29 K
  obtain ⟨v,lower,upper,tail⟩ := bounded_odd_lift 15447551743 33059881728
    8 129140163 L (by decide) (by decide)
  change 2^L ∣ shortcutStep^[8] (sourceB v)+1 at tail
  rw [B_to_tail] at tail
  have oddCoprime : Nat.Coprime (2:ℕ) (3^8) := by decide
  have dyadic : 2^L ∣ mass (jointIndex v) :=
    (oddCoprime.pow_left L).dvd_of_dvd_mul_right (by rwa [mul_comm] at tail)
  have small : sourceB v < 2^(L+37) := by
    have vbound := Nat.mul_lt_mul_of_pos_left upper
      (show 0<(33059881728:ℕ) by decide)
    have sc : 15447551743 ≤ 15447551743*2^L :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_add]
    norm_num
    dsimp [sourceB]
    omega
  have pos : 0 < sourceB v := by dsimp [sourceB]; omega
  have hsize := (Nat.log2_lt pos.ne').mpr small
  have Btail : 2^L ∣ shortcutStep^[8] (sourceB v)+1 := by
    rw [B_to_tail]
    exact Nat.dvd_mul_left_of_dvd dyadic _
  exact ⟨L,v,big,lower,dyadic,pos,
    full_horizon_of_odd_tail pos (B_prefix v) Btail (by omega) growth⟩

/-- Arbitrarily large F6 indices and dyadic heights have both physical
parents in the actual original sparse set. -/
theorem cofinal_joint_sparse (K : ℕ) :
    ∃ j h w : ℕ, K < j ∧ K < h ∧ w%2=1 ∧ mass j=2^h*w ∧
      Sparse (parent j) ∧ Sparse (helper j) := by
  obtain ⟨L,v,big,low,div,live⟩ := live_with_long_tail K
  have pos : 0 < mass (jointIndex v) := by dsimp [mass,jointIndex]; omega
  obtain ⟨h,w,odd,phase⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have lo : L ≤ h := by
    by_contra! out
    have dv : (2:ℕ)^(h+1) ∣ mass (jointIndex v) :=
      (Nat.pow_dvd_pow 2 (by omega : h+1 ≤ L)).trans div
    rw [phase,pow_succ] at dv
    have two : 2 ∣ w := Nat.dvd_of_mul_dvd_mul_left (by positivity) dv
    have a := Nat.odd_iff.mp odd
    have b := Nat.mod_eq_zero_of_dvd two
    omega
  have powPos := Nat.lt_two_pow_self (n:=L)
  exact ⟨jointIndex v,h,w,by dsimp [jointIndex]; omega,by omega,Nat.odd_iff.mp odd,phase,
    both_sparse live⟩

/-- The cofinal joint witnesses are paid by the literal original Below
and have unbounded upper helper clocks. -/
theorem cofinal_paid_callbacks (K : ℕ) :
    ∃ j h w : ℕ, K < j ∧ K < h ∧ w%2=1 ∧ mass j=2^h*w ∧ Sparse (parent j) ∧
      ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (parent j) → Q P (parent j) := by
  obtain ⟨j,h,w,lj,lh,odd,phase,sB,sC⟩ := cofinal_joint_sparse K
  exact ⟨j,h,w,lj,lh,odd,phase,sB,
    fun P hp below => callback_of_sparse_helper hp j sC below⟩

end JointSupport

#print axioms parent_mass
#print axioms helper_admission
#print axioms lower_helper
#print axioms lower_parent
#print axioms upper_helper
#print axioms upper_tail
#print axioms upper_parent
#print axioms meetings
#print axioms callback_iff_helper
#print axioms callback_of_sparse_helper
#print axioms cofinal_joint_sparse
#print axioms cofinal_paid_callbacks

end CollatzConjecture.Profile214GapThreeF6
