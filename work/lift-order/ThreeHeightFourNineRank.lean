import Collatz.Community.Ledger.ThreeHeightFourTransferRank
import Collatz.Community.Ledger.TriplingProfile214Core

/-! The nine existing Mali/Dingus8 height-four paths at one compatible rank.
Six of these full progressions are new; whole height four remains open. -/
namespace CollatzConjecture.ThreeHeightFourNineRank
open TriplingNineStackedThree ThreeOriginalPrices ThreeSourceNormalForms
open TriplingAffineRoute TriplingTowerForkRoute
open private rank_cap rank_off_bottom scale224 scale303 scale314 low303 original_below
  selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private low224 moderate314 q224_high q224_height19 q224_height21 source224Full
  original_at_full q303_all21 q314_all20 companion_paid seed_paid odd_exact
  from Collatz.Community.Ledger.ThreeSharedEndpointRank
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

def Nine (b : ℕ) : Prop :=
  b % 248832 ∈ [1819, 11035, 57115, 66331, 93979, 158491, 167707, 176923, 241435]

private instance nineDecidable (b : ℕ) : Decidable (Nine b) := by
  unfold Nine
  infer_instance

def W (b : ℕ) : ℕ :=
  if (b % 288 = 244 ∧ ¬2^21 ∣ b - 20) ∨
      (b % 144 = 91 ∧ ¬2^21 ∣ 3*b - 1 ∧ b % 82944 ≠ 11035 ∧ ¬Nine b) ∨
      b % 9437184 = 6010930 then
    ThreeHeightFourTransferRank.W b
  else 1048576 * ThreeHeightFourTransferRank.W b

private abbrev Cheap (b : ℕ) : Prop :=
  (b % 288 = 244 ∧ ¬2^21 ∣ b - 20) ∨
  (b % 144 = 91 ∧ ¬2^21 ∣ 3*b - 1 ∧ b % 82944 ≠ 11035 ∧ ¬Nine b) ∨
  b % 9437184 = 6010930

private theorem bound (b : ℕ) : W b ≤ 1048576*ThreeHeightFourTransferRank.W b := by
  unfold W
  split <;> omega

private theorem full (b : ℕ) (h : ¬Cheap b) :
    W b=1048576*ThreeHeightFourTransferRank.W b := by
  exact ite_eq_right h

private theorem prior_below {P : ℕ→Prop} {b : ℕ}
    (eqn : W b=1048576*ThreeHeightFourTransferRank.W b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeHeightFourTransferRank.W P b := by
  intro c pc ac lt
  apply below c pc ac
  calc W c ≤ 1048576*ThreeHeightFourTransferRank.W c := bound c
       _ < 1048576*ThreeHeightFourTransferRank.W b :=
         Nat.mul_lt_mul_of_pos_left lt (by decide)
       _ = W b := eqn.symm

private theorem cap (b : ℕ) : W b ≤ 125344325566464*rank b := by
  calc W b ≤ 1048576*ThreeHeightFourTransferRank.W b := bound b
       _ ≤ 1048576*(119537664*rank b) := Nat.mul_le_mul_left _ (rank_cap b)
       _ = 125344325566464*rank b := by ring

private theorem fixed (b : ℕ) (off : ¬Bottom b) : W b=125344325566464*rank b := by
  have nc : ¬Cheap b := by
    rintro (⟨h,_⟩|⟨h,_,_,_⟩|h)
    · exact off (Or.inl h)
    · exact off (Or.inr (Or.inl h))
    · exact off (Or.inr (Or.inr (by omega)))
  rw [full b nc,rank_off_bottom b off]
  ring

private theorem own224 (k : ℕ) :
    (2^21 ∣ (244+288*k)-20) ↔ (2^19 ∣ 56+72*k) := by
  norm_num
  omega

private theorem full224 (k : ℕ) (high : 2^19∣56+72*k) :
    W (244+288*k)=1048576*ThreeHeightFourTransferRank.W (244+288*k) := by
  apply full
  have hi := (own224 k).mpr high
  rintro (⟨_,lo⟩|⟨bad,_,_,_⟩|bad)
  · exact lo hi
  · omega
  · omega

set_option maxHeartbeats 1000000 in
private theorem full303 (i : ℕ) (high : 2^21∣272+432*i) :
    W (91+144*i)=1048576*ThreeHeightFourTransferRank.W (91+144*i) := by
  apply full
  rintro (⟨bad,_⟩|⟨_,lo,_,_⟩|bad)
  · omega
  · norm_num at high lo
    omega
  · omega

private theorem full_mark (i : ℕ) (mark : i%576=76) :
    W (91+144*i)=1048576*ThreeHeightFourTransferRank.W (91+144*i) := by
  apply full
  rintro (⟨bad,_⟩|⟨_,_,bad,_⟩|bad)
  · omega
  · apply bad;omega
  · omega

private theorem special_unpaid (h : ℕ) (mark : (82+288*h)%9437184=6010930) :
    ¬((2^20∣46+162*h) ∨ (2^61∣56+216*h) ∨
      (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) := by
  rintro (hi|hi|⟨g,w,eqn,_⟩)
  · have small := (by decide : (8:ℕ)∣2^20).trans hi
    omega
  · have small := (by decide : (64:ℕ)∣2^61).trans hi
    omega
  · have dv : 256∣4^(g+11) := by
      have d := Nat.pow_dvd_pow (4:ℕ) (by omega : 4≤g+11)
      norm_num at d
      exact d
    obtain ⟨z,hz⟩ := dv
    rw [hz] at eqn
    rw [Nat.mul_assoc] at eqn
    omega

private theorem full314 (h : ℕ)
    (paid : (2^20∣46+162*h) ∨ (2^61∣56+216*h) ∨
      (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) :
    W (82+288*h)=1048576*ThreeHeightFourTransferRank.W (82+288*h) := by
  apply full
  rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|mark)
  · omega
  · omega
  · exact special_unpaid h mark paid

private theorem cheap224_price (k : ℕ) (lo : ¬2^19∣56+72*k) :
    W (244+288*k)≤7296*(244+288*k) := by
  have cheap : Cheap (244+288*k) := Or.inl ⟨by omega,fun h=>lo ((own224 k).mp h)⟩
  change (if Cheap _ then _ else _)≤_
  rw [ite_eq_left cheap,scale224 k,low224 k lo,residueRank_224]
  split <;> omega

private theorem cheap303_price (i : ℕ) (lo : ¬2^21∣272+432*i)
    (mark : (91+144*i)%82944≠11035) (notnine : ¬Nine (91+144*i))
    (fee : i%8≠5) : W (91+144*i)=81*(91+144*i) := by
  have cheap : Cheap (91+144*i) := Or.inr (Or.inl
    ⟨by omega,by simpa only [show 3*(91+144*i)-1=272+432*i by omega] using lo,mark,notnine⟩)
  change (if Cheap _ then _ else _)=_
  rw [ite_eq_left cheap]
  change (if _ then _ else _)=_
  rw [ite_eq_left ⟨by omega,by simpa only [show 3*(91+144*i)-1=272+432*i by omega] using lo,mark⟩,
    low303 i lo,residueRank_303,ite_eq_right fee]

private theorem cheap314_price (t : ℕ) :
    W (6010930+9437184*t)=933888*(6010930+9437184*t) := by
  have cheap : Cheap (6010930+9437184*t) := Or.inr (Or.inr (by omega))
  change (if Cheap _ then _ else _)=_
  rw [ite_eq_left cheap]
  have form : 6010930+9437184*t=82+288*(20871+32768*t) := by ring
  rw [form,scale314,moderate314 _ (by omega)]
  ring

private theorem caller_floor (b : ℕ) (hn : Nine b) (row : b%288=91) (_phase : b%32=27) :
    84934656*b ≤ W b := by
  have nc : ¬Cheap b := by
    rintro (⟨bad,_⟩|⟨_,_,_,bad⟩|bad)
    · omega
    · exact bad hn
    · omega
  have form : b=91+144*(b/144) := by omega
  have lo : ¬2^21∣272+432*(b/144) := by
    intro hi
    have sm := (by decide : (32:ℕ)∣2^21).trans hi
    omega
  have fee : (b/144)%8≠5 := by omega
  have old : 81*b≤ThreeHeightFourTransferRank.W b := by
    change 81*b≤(if b%144=91 ∧ ¬2^21∣3*b-1 ∧ b%82944≠11035 then
      ThreeSharedEndpointRank.W b else 57*ThreeSharedEndpointRank.W b)
    have price : ThreeSharedEndpointRank.W b=81*b := by
      conv_lhs => rw [form,low303 _ lo,residueRank_303,ite_eq_right fee]
      omega
    split
    · rw [price]
    · rw [price]; omega
  rw [full b nc]
  have := Nat.mul_le_mul_left 1048576 old
  omega

private theorem request_0_0 (t : ℕ) : W (18313291+18874368*t)<W (241435+248832*t) := by
  have upper : W (18313291+18874368*t)≤81*(18313291+18874368*t) := by
    have h := cheap303_price (127175+131072*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 18313291+18874368*t=91+144*(127175+131072*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (241435+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_0_1 (t : ℕ) : W (814843+839808*t)<W (241435+248832*t) := by
  have upper : W (814843+839808*t)≤81*(814843+839808*t) := by
    have h := cheap303_price (5658+5832*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 814843+839808*t=91+144*(5658+5832*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (241435+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_1_0 (t : ℕ) : W (5346379+14155776*t)<W (93979+248832*t) := by
  have upper : W (5346379+14155776*t)≤81*(5346379+14155776*t) := by
    have h := cheap303_price (37127+98304*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 5346379+14155776*t=91+144*(37127+98304*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (93979+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_2_0 (t : ℕ) : W (3311380+452984832*t)<W (1819+248832*t) := by
  have upper : W (3311380+452984832*t)≤7296*(3311380+452984832*t) := by
    have h := cheap224_price (11497+1572864*t) (by norm_num; omega)
    have eqn : 3311380+452984832*t=244+288*(11497+1572864*t) := by ring
    rw [eqn]
    exact h
  have lower := caller_floor (1819+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_2_1 (t : ℕ) : W (6139+839808*t)<W (1819+248832*t) := by
  have upper : W (6139+839808*t)≤81*(6139+839808*t) := by
    have h := cheap303_price (42+5832*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 6139+839808*t=91+144*(42+5832*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (1819+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_3_0 (t : ℕ) : W (69316372+301989888*t)<W (57115+248832*t) := by
  have upper : W (69316372+301989888*t)≤7296*(69316372+301989888*t) := by
    have h := cheap224_price (240681+1048576*t) (by norm_num; omega)
    have eqn : 69316372+301989888*t=244+288*(240681+1048576*t) := by ring
    rw [eqn]
    exact h
  have lower := caller_floor (57115+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_3_1 (t : ℕ) : W (192763+839808*t)<W (57115+248832*t) := by
  have upper : W (192763+839808*t)≤81*(192763+839808*t) := by
    have h := cheap303_price (1338+5832*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 192763+839808*t=91+144*(1338+5832*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (57115+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_4_0 (t : ℕ) : W (1502731+2359296*t)<W (158491+248832*t) := by
  have upper : W (1502731+2359296*t)≤81*(1502731+2359296*t) := by
    have h := cheap303_price (10435+16384*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 1502731+2359296*t=91+144*(10435+16384*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (158491+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_4_1 (t : ℕ) : W (1901899+2985984*t)<W (158491+248832*t) := by
  have upper : W (1901899+2985984*t)≤81*(1901899+2985984*t) := by
    have h := cheap303_price (13207+20736*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 1901899+2985984*t=91+144*(13207+20736*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (158491+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_4_2 (t : ℕ) : W (6010930+9437184*t)<W (158491+248832*t) := by
  have upper : W (6010930+9437184*t)≤933888*(6010930+9437184*t) := by
    exact le_of_eq (cheap314_price t)
  have lower := caller_floor (158491+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_5_0 (t : ℕ) : W (627787+14155776*t)<W (11035+248832*t) := by
  have upper : W (627787+14155776*t)≤81*(627787+14155776*t) := by
    have h := cheap303_price (4359+98304*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 627787+14155776*t=91+144*(4359+98304*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (11035+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_6_0 (t : ℕ) : W (161002324+603979776*t)<W (66331+248832*t) := by
  have upper : W (161002324+603979776*t)≤7296*(161002324+603979776*t) := by
    have h := cheap224_price (559035+2097152*t) (by norm_num; omega)
    have eqn : 161002324+603979776*t=244+288*(559035+2097152*t) := by ring
    rw [eqn]
    exact h
  have lower := caller_floor (66331+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_6_1 (t : ℕ) : W (223867+839808*t)<W (66331+248832*t) := by
  have upper : W (223867+839808*t)≤81*(223867+839808*t) := by
    have h := cheap303_price (1554+5832*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 223867+839808*t=91+144*(1554+5832*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (66331+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_7_0 (t : ℕ) : W (305301268+452984832*t)<W (167707+248832*t) := by
  have upper : W (305301268+452984832*t)≤7296*(305301268+452984832*t) := by
    have h := cheap224_price (1060073+1572864*t) (by norm_num; omega)
    have eqn : 305301268+452984832*t=244+288*(1060073+1572864*t) := by ring
    rw [eqn]
    exact h
  have lower := caller_floor (167707+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_7_1 (t : ℕ) : W (566011+839808*t)<W (167707+248832*t) := by
  have upper : W (566011+839808*t)≤81*(566011+839808*t) := by
    have h := cheap303_price (3930+5832*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 566011+839808*t=91+144*(3930+5832*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (167707+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private theorem request_8_0 (t : ℕ) : W (10064971+14155776*t)<W (176923+248832*t) := by
  have upper : W (10064971+14155776*t)≤81*(10064971+14155776*t) := by
    have h := cheap303_price (69895+98304*t) (by norm_num; omega)
      (by omega) (by simp only [Nine,List.mem_cons,List.not_mem_nil,or_false]; omega) (by omega)
    have eqn : 10064971+14155776*t=91+144*(69895+98304*t) := by ring
    rw [eqn,h]
  have lower := caller_floor (176923+248832*t)
    (by simp [Nine,Nat.add_mod]) (by omega) (by omega)
  omega

private def gate_0 (x : Form) : Bool := decide (x∈[(18313291, 18874368), (814843, 839808)])

private theorem path_0 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (241435+248832*t)) :
    P (241435+248832*t)↔P (9*(241435+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_0 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_0,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl
    · exact request_0_0 t
    · exact request_0_1 t
  have h := walk_label hp gate [0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 3, 4, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 3, 3, 0, 3, 0, 5, 0, 3, 0] (241435,248832) (2172914,2239488) (by decide +kernel)
  have eqn : 9*(241435+248832*t)-1=2172914+2239488*t := by omega
  rw [eqn]
  exact h

private def gate_1 (x : Form) : Bool := decide (x∈[(5346379, 14155776)])

private theorem path_1 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (93979+248832*t)) :
    P (93979+248832*t)↔P (9*(93979+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_1 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_1,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl
    · exact request_1_0 t
  have h := walk_label hp gate [2, 0, 0, 0, 0, 0, 0, 3, 0, 3, 3, 4, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 3, 0, 3, 3, 0, 3, 3, 0, 3, 0] (93979,248832) (845810,2239488) (by decide +kernel)
  have eqn : 9*(93979+248832*t)-1=845810+2239488*t := by omega
  rw [eqn]
  exact h

private def gate_2 (x : Form) : Bool := decide (x∈[(3311380, 452984832), (6139, 839808)])

private theorem path_2 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (1819+248832*t)) :
    P (1819+248832*t)↔P (9*(1819+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_2 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_2,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl
    · exact request_2_0 t
    · exact request_2_1 t
  have h := walk_label hp gate [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 4, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 3, 3, 0, 3, 0, 5, 0, 3, 0] (1819,248832) (16370,2239488) (by decide +kernel)
  have eqn : 9*(1819+248832*t)-1=16370+2239488*t := by omega
  rw [eqn]
  exact h

private def gate_3 (x : Form) : Bool := decide (x∈[(69316372, 301989888), (192763, 839808)])

private theorem path_3 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (57115+248832*t)) :
    P (57115+248832*t)↔P (9*(57115+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_3 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_3,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl
    · exact request_3_0 t
    · exact request_3_1 t
  have h := walk_label hp gate [0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 4, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 3, 0, 5, 0, 3, 0] (57115,248832) (514034,2239488) (by decide +kernel)
  have eqn : 9*(57115+248832*t)-1=514034+2239488*t := by omega
  rw [eqn]
  exact h

private def gate_4 (x : Form) : Bool := decide (x∈[(1502731, 2359296), (1901899, 2985984), (6010930, 9437184)])

private theorem path_4 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (158491+248832*t)) :
    P (158491+248832*t)↔P (9*(158491+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_4 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_4,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl | rfl
    · exact request_4_0 t
    · exact request_4_1 t
    · exact request_4_2 t
  have h := walk_label hp gate [2, 0, 0, 3, 0, 0, 3, 0, 3, 3, 4, 1, 2, 1, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 0, 0, 0, 0, 3, 0, 3, 3, 4, 1, 2, 1, 2, 1, 1, 2, 2, 1, 1, 3, 0, 3, 0, 0, 3, 3, 3, 0, 3, 3, 0, 0, 3, 3, 0, 3, 0, 4, 2, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 3, 0, 3, 3, 0, 3, 3, 0, 3, 0] (158491,248832) (1426418,2239488) (by decide +kernel)
  have eqn : 9*(158491+248832*t)-1=1426418+2239488*t := by omega
  rw [eqn]
  exact h

private def gate_5 (x : Form) : Bool := decide (x∈[(627787, 14155776)])

private theorem path_5 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (11035+248832*t)) :
    P (11035+248832*t)↔P (9*(11035+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_5 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_5,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl
    · exact request_5_0 t
  have h := walk_label hp gate [2, 0, 0, 0, 0, 0, 0, 3, 0, 3, 3, 4, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 3, 0, 3, 3, 0, 3, 3, 0, 3, 0] (11035,248832) (99314,2239488) (by decide +kernel)
  have eqn : 9*(11035+248832*t)-1=99314+2239488*t := by omega
  rw [eqn]
  exact h

private def gate_6 (x : Form) : Bool := decide (x∈[(161002324, 603979776), (223867, 839808)])

private theorem path_6 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (66331+248832*t)) :
    P (66331+248832*t)↔P (9*(66331+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_6 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_6,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl
    · exact request_6_0 t
    · exact request_6_1 t
  have h := walk_label hp gate [0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 2, 2, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 5, 0, 3, 0] (66331,248832) (596978,2239488) (by decide +kernel)
  have eqn : 9*(66331+248832*t)-1=596978+2239488*t := by omega
  rw [eqn]
  exact h

private def gate_7 (x : Form) : Bool := decide (x∈[(305301268, 452984832), (566011, 839808)])

private theorem path_7 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (167707+248832*t)) :
    P (167707+248832*t)↔P (9*(167707+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_7 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_7,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl
    · exact request_7_0 t
    · exact request_7_1 t
  have h := walk_label hp gate [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 4, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 3, 3, 0, 3, 0, 5, 0, 3, 0] (167707,248832) (1509362,2239488) (by decide +kernel)
  have eqn : 9*(167707+248832*t)-1=1509362+2239488*t := by omega
  rw [eqn]
  exact h

private def gate_8 (x : Form) : Bool := decide (x∈[(10064971, 14155776)])

private theorem path_8 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (176923+248832*t)) :
    P (176923+248832*t)↔P (9*(176923+248832*t)-1) := by
  have gate : ∀ x : Form,0<value x t → value x t%9=1 → gate_8 x=true →
      (P (value x t)↔P (9*value x t-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate_8,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl
    · exact request_8_0 t
  have h := walk_label hp gate [2, 0, 0, 0, 0, 0, 0, 3, 0, 3, 3, 4, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 3, 0, 3, 3, 0, 3, 3, 0, 3, 0] (176923,248832) (1592306,2239488) (by decide +kernel)
  have eqn : 9*(176923+248832*t)-1=1592306+2239488*t := by omega
  rw [eqn]
  exact h

private theorem nine_paid {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (b : ℕ) (hn : Nine b) (below : TriplingAgreementBelowWith W P b) :
    P b↔P (9*b-1) := by
  simp only [Nine,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · have eqn : b=1819+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_2 hp _ below
  · have eqn : b=11035+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_5 hp _ below
  · have eqn : b=57115+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_3 hp _ below
  · have eqn : b=66331+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_6 hp _ below
  · have eqn : b=93979+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_1 hp _ below
  · have eqn : b=158491+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_4 hp _ below
  · have eqn : b=167707+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_7 hp _ below
  · have eqn : b=176923+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_8 hp _ below
  · have eqn : b=241435+248832*(b/248832) := by omega
    rw [eqn] at below ⊢
    exact path_0 hp _ below

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9*n - 1))) ↔
    ((∀ k : ℕ, ¬2^19 ∣ 56 + 72*k →
        TriplingAgreementBelowWith W P (244 + 288*k) →
        (P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1))) ∧
     (∀ i : ℕ, ¬2^21 ∣ 272 + 432*i → i % 576 ≠ 76 → ¬Nine (91 + 144*i) →
        TriplingAgreementBelowWith W P (91 + 144*i) →
        (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1))) ∧
     (∀ h : ℕ, ¬((2^20 ∣ 46 + 162*h) ∨ (2^61 ∣ 56 + 216*h) ∨
          (∃ g w : ℕ, 3*(82 + 288*h) = 278 + 4^(g+11)*w ∧ (3^(g+8)*w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288*h) →
        (P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _=>all _ (by omega) (by omega),
      fun i _ _ _ _=>all _ (by omega) (by omega),
      fun h _ _=>all _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩ n positive unit
    apply agreement_of_rank_change hp (W:=W) (M:=125344325566464) (by decide)
      (fun c _ _=>cap c) (fun b _ _ off=>fixed b off) ?_ positive unit
    intro b _ _ _ bottom below
    rcases bottom with row | row | row
    · obtain ⟨k,rfl⟩ : ∃k,b=244+288*k := ⟨b/288,by omega⟩
      by_cases hi19 : 2^19∣56+72*k
      · have prior := prior_below (full224 k hi19) below
        have oldBelow := original_below (scale224 k) prior
        by_cases hi27 : 2^27 ∣ 56+72*k
        · obtain ⟨m,eqn⟩ := hi27
          exact q224_high hp k 27 m (by decide) eqn oldBelow
        by_cases hi22 : 2^22 ∣ 56+72*k
        · have original := original_at_full (source224Full k hi19 hi27) oldBelow
          obtain ⟨m,eqn⟩ := hi22
          exact ThreeRow224From22.q224_from22 hp k m eqn original
        by_cases at20 : (2^20 ∣ 56+72*k) ∧ ¬2^21 ∣ 56+72*k
        · have original := original_at_full (source224Full k hi19 hi27) oldBelow
          obtain ⟨m,eqn⟩ := at20.1
          exact ThreeRow224Height20.q224_height20 hp k m (odd_exact 20 _ m eqn at20.2) eqn original
        by_cases hi21 : 2^21 ∣ 56+72*k
        · obtain ⟨m,eqn⟩ := hi21
          exact q224_height21 hp k m (odd_exact 21 _ m eqn hi22) eqn oldBelow
        have hi20 : ¬2^20 ∣ 56+72*k := fun h=>at20 ⟨h,hi21⟩
        obtain ⟨m,eqn⟩ := hi19
        exact q224_height19 hp k m (odd_exact 19 _ m eqn hi20) eqn oldBelow
      · exact row224 k hi19 below
    · obtain ⟨i,rfl⟩ : ∃i,b=91+144*i := ⟨b/144,by omega⟩
      by_cases high : 2^21 ∣ 272+432*i
      · have prior := prior_below (full303 i high) below
        have oldBelow := original_below (scale303 i high) prior
        obtain ⟨m,eqn⟩ := high
        exact q303_all21 hp i 21 m (by decide) eqn oldBelow
      by_cases mark : i%576=76
      · have prior := prior_below (full_mark i mark) below
        obtain ⟨u,hu⟩ : ∃u,i=76+576*u := ⟨i/576,by omega⟩
        have hb : 91+144*i=11035+82944*u := by omega
        rw [hb] at prior ⊢
        exact selected_paid hp u prior
      by_cases nine : Nine (91+144*i)
      · exact nine_paid hp _ nine below
      exact row303 i high mark nine below
    · obtain ⟨h,rfl⟩ : ∃h,b=82+288*h := ⟨b/288,by omega⟩
      by_cases paid : (2^20∣46+162*h) ∨ (2^61∣56+216*h) ∨
          (∃g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)
      · have prior := prior_below (full314 h paid) below
        have oldBelow := original_below (scale314 h) prior
        rcases paid with high|aligned|⟨g,w,eqn,phase⟩
        · obtain ⟨m,eqn⟩ := high
          exact q314_all20 hp h 20 m (by decide) eqn oldBelow
        · obtain ⟨m,eqn⟩ := aligned
          exact companion_paid hp h 61 m (by decide) eqn oldBelow
        · exact seed_paid hp h g w eqn phase oldBelow
      · exact row314 h paid below

#print axioms Nine
#print axioms W
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeHeightFourNineRank
