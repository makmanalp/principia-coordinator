import Collatz.Community.Ledger.OriginalWalletCappedContact
import Collatz.Community.Ledger.TriplingSparseUpperReceiver
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! # Logarithmic signed-word threshold with direct literal-horizon receivers

Formalizes the last section of @kelvinleung's note n-eae50bccda (part lean-3c9ea7c4236d).
For every `H` there is an actual parent `B = 10+144k` in `TriplingMersenneSupport.S` with
`2^(4H+99) ≤ B < 2^(78H+687)` such that

* a direct receiver `Y > 0`, `196609*Y < B`, reaches the upper endpoint itself:
  `shortcutStep^[D] Y = 9*B-1` with `D ≤ 18H+120` and `D ≤ B.log2+1`
  (seed 89 at height `H+4` from `TriplingSparseUpperReceiver.inverse_prefix`,
  `N = 2(g+24)`, `choose_parameter H (g+3) z N`, `Z = z+2^(g+4) r`);
* the lower endpoint is paid at step 81 (`TriplingSparseLowerLabel.first_label`);
* hence `¬ TriplingFullHorizonResidual.Residual4 B`, through the lower-forward plus
  upper-inverse branch of `TriplingShortAncestorResidual.extended`;
* there is no signed word of length `w` with `3*w+3 ≤ H` joining `9B-1` and `B`
  (either direction) in the grammar `Move`: ordinary meetings at independent clocks `≤ 3`
  (covering shortcuts, their inverses and A/J, `x ↔ 4x+1` for odd `x`), literal gates
  `c ↔ 9c-1` at `c > 0`, `c % 9 = 1`, `OneFamilyChainEndToEnd.V c < B`, and paid interval
  links `y ↔ 1` at `0 < y`, `196609*y ≤ B`;
* a word of length `D+83` does exist (from the two actual paid visits).

The lower bound reuses `TriplingSparseSignedPrefix.signed_contact` with the same seed;
each ordinary move adds at most 3 to each clock, and the final shift `T^3` moves the
clock from `9B-1` to `v = T^3(9B-1)`. Calibration only: nothing here proves
`OneFamilyResidual.StepOn Residual4`. -/

namespace CollatzConjecture.LogarithmicSignedReceivers

open Function TriplingSparseWitness TriplingSparseSignedPrefix TriplingSparseObstruction
open TriplingMersenneSupport (S paperRequests initialRequests chunks)
open TriplingOneFamilySparseRequests (RequestRay parent source sparse_of_request)
open OneFamilyPaperRequestBounds (decodeChunk)

set_option maxHeartbeats 4000000

/-! ## The signed grammar -/

/-- One ordinary move of the larger grammar: a meeting at independent clocks at most 3. -/
def OrdMeet (x y : ℕ) : Prop :=
  ∃ p ≤ 3, ∃ q ≤ 3, shortcutStep^[p] x = shortcutStep^[q] y

/-- A literal gate `c ↔ 9c-1` at an admitted earlier parent. -/
def Gate (B x y : ℕ) : Prop :=
  ∃ c, 0 < c ∧ c%9=1 ∧ OneFamilyChainEndToEnd.V c < B ∧
    ((x=c ∧ y=9*c-1) ∨ (x=9*c-1 ∧ y=c))

/-- A paid interval link `y ↔ 1`. -/
def PaidLink (B x y : ℕ) : Prop :=
  ∃ z, 0 < z ∧ 196609*z ≤ B ∧ ((x=z ∧ y=1) ∨ (x=1 ∧ y=z))

def Move (B x y : ℕ) : Prop := OrdMeet x y ∨ Gate B x y ∨ PaidLink B x y

/-- `Word B w x y`: a signed word of length `w` from `x` to `y`. -/
inductive Word (B : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Word B 0 x x
  | cons {w x y z : ℕ} : Move B x y → Word B w y z → Word B (w+1) x z

theorem move_shortcut (B x : ℕ) : Move B x (shortcutStep x) :=
  Or.inl ⟨1,by omega,0,by omega,rfl⟩

theorem move_inverse (B x : ℕ) : Move B (shortcutStep x) x :=
  Or.inl ⟨0,by omega,1,by omega,rfl⟩

theorem aj_meet (x : ℕ) (hx : x%2=1) : shortcutStep^[3] (4*x+1)=shortcutStep x := by
  have h1 : shortcutStep (4*x+1)=6*x+2 := by
    rw [shortcutStep,if_neg (by rw [Nat.even_iff]; omega)]; omega
  have h2 : shortcutStep (6*x+2)=3*x+1 := by
    rw [shortcutStep,if_pos (by rw [Nat.even_iff]; omega)]; omega
  have h3 : shortcutStep (3*x+1)=(3*x+1)/2 := by
    rw [shortcutStep,if_pos (by rw [Nat.even_iff]; omega)]
  have h4 : shortcutStep x=(3*x+1)/2 := by
    rw [shortcutStep,if_neg (by rw [Nat.even_iff]; omega)]
  show shortcutStep (shortcutStep (shortcutStep (4*x+1)))=_
  rw [h1,h2,h3,h4]

/-- A/J, forward. -/
theorem move_aj (B x : ℕ) (hx : x%2=1) : Move B x (4*x+1) :=
  Or.inl ⟨1,by omega,3,by omega,(aj_meet x hx).symm⟩

/-- A/J, backward. -/
theorem move_ja (B x : ℕ) (hx : x%2=1) : Move B (4*x+1) x :=
  Or.inl ⟨3,by omega,1,by omega,aj_meet x hx⟩

theorem move_symm {B x y : ℕ} (h : Move B x y) : Move B y x := by
  rcases h with ⟨p,hp,q,hq,e⟩ | ⟨c,cp,cm,cv,hxy⟩ | ⟨u,up,uc,hxy⟩
  · exact Or.inl ⟨q,hq,p,hp,e.symm⟩
  · exact Or.inr (Or.inl ⟨c,cp,cm,cv,by omega⟩)
  · exact Or.inr (Or.inr ⟨u,up,uc,by omega⟩)

theorem word_snoc {B w x y z : ℕ} (h : Word B w x y) (m : Move B y z) :
    Word B (w+1) x z := by
  revert m
  induction h with
  | nil x => intro m; exact Word.cons m (Word.nil z)
  | cons m' _ ih => intro m; exact Word.cons m' (ih m)

theorem word_reverse {B w x y : ℕ} (h : Word B w x y) : Word B w y x := by
  induction h with
  | nil x => exact Word.nil x
  | cons m _ ih => exact word_snoc ih (move_symm m)

theorem word_append {B a b x y z : ℕ} (h1 : Word B a x y) (h2 : Word B b y z) :
    Word B (a+b) x z := by
  revert h2
  induction h1 with
  | nil x => intro h2; simpa using h2
  | cons m _ ih => intro h2; rw [Nat.add_right_comm]; exact Word.cons m (ih h2)

theorem word_forward (B j y : ℕ) : Word B j y (shortcutStep^[j] y) := by
  induction j generalizing y with
  | zero => exact Word.nil y
  | succ j ih => rw [iterate_succ_apply]; exact Word.cons (move_shortcut B y) (ih _)

/-! ## Clock algebra and the lower bound -/

private theorem compose {a b p q u x y : ℕ} (e : shortcutStep^[a] u = shortcutStep^[b] x)
    (m : shortcutStep^[p] x = shortcutStep^[q] y) :
    shortcutStep^[a+p] u = shortcutStep^[b+q] y := by
  calc shortcutStep^[a+p] u = shortcutStep^[p] (shortcutStep^[a] u) := by
        rw [Nat.add_comm, iterate_add_apply]
    _ = shortcutStep^[p] (shortcutStep^[b] x) := by rw [e]
    _ = shortcutStep^[b] (shortcutStep^[p] x) := by
        rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
    _ = shortcutStep^[b] (shortcutStep^[q] y) := by rw [m]
    _ = shortcutStep^[b+q] y := by rw [iterate_add_apply]

private theorem shift3 {a b u x : ℕ} (e : shortcutStep^[a] u = shortcutStep^[b] x) :
    shortcutStep^[a] (shortcutStep^[3] u) = shortcutStep^[b+3] x := by
  rw [← iterate_add_apply]; exact compose e rfl

private theorem le_V (c : ℕ) : c ≤ OneFamilyChainEndToEnd.V c := by
  by_cases h : TriplingMersenneSupport.S c
  · exact le_of_eq (OriginalWalletGraph.V_sparse h).symm
  · rw [OriginalWalletGraph.V_not h]; omega

/-- Abstract lower bound: from the two first-contact facts at clock cap `H`, no signed word of
length `w` with `3*w+3 ≤ H` (more precisely, with the running clocks below the cap) reaches `B`. -/
theorem no_short_word {B H : ℕ} (hB : B%9=1) (big : 6 ≤ B)
    (cheap : ∀ y i g : ℕ, i ≤ H → g ≤ H → 6*y ≤ B →
      shortcutStep^[i] (shortcutStep^[3] (9*B-1)) ≠ shortcutStep^[g] y)
    (onlySelf : ∀ c y i g : ℕ, 0<c → c ≤ B → c%9=1 → (y=c ∨ y=9*c-1) → i ≤ H → g ≤ H →
      shortcutStep^[i] (shortcutStep^[3] (9*B-1)) = shortcutStep^[g] y → c=B ∧ y=9*B-1) :
    ∀ {w x z : ℕ}, Word B w x z → z=B → ∀ a b : ℕ,
      shortcutStep^[a] (9*B-1) = shortcutStep^[b] x → a+3*w+3 ≤ H → b+3*w+3 ≤ H → False := by
  intro w x z word
  induction word with
  | nil x =>
    intro hz a b e ha hb
    have h := onlySelf B x a (b+3) (by omega) le_rfl hB (Or.inl hz) (by omega) (by omega) (shift3 e)
    omega
  | cons mv _ ih =>
    intro hz a b e ha hb
    rcases mv with ⟨p,hp,q,hq,em⟩ | ⟨c,cp,cm,cv,hxy⟩ | ⟨u,up,uc,hxy⟩
    · exact ih hz (a+p) (b+q) (compose e em) (by omega) (by omega)
    · have cl := (le_V c).trans_lt cv
      have h := onlySelf c _ a (b+3) cp cl.le cm (by omega) (by omega) (by omega) (shift3 e)
      omega
    · exact cheap _ a (b+3) (by omega) (by omega) (by omega) (shift3 e)

/-! ## The construction -/

private theorem reserve (g : ℕ) : 2^(2*(g+24)) * 2^(g+24) ≤ 3^(2*(g+24)) := by
  have le := Nat.pow_le_pow_left (show 2^3 ≤ (3:ℕ)^2 by decide) (g+24)
  rw [←pow_mul,←pow_mul] at le
  rw [←pow_add]; convert le using 2; omega

private theorem upper_at (k : ℕ) :
    shortcutStep^[3] (9*(10+144*k)-1)=6*(17+243*k)-1 := by
  have e := shortcutIterate_add_pow 3 89 (162*k)
  rw [show 9*(10+144*k)-1=89+2^3*(162*k) by omega,e,
    show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]; omega

private theorem certificate (k : ℕ) (hk : 1 ≤ k)
    (surv : ∀ i ≤ (39+576*k).size, 39+576*k ≤ shortcutStep^[i] (39+576*k)) :
    oorWitness (10+144*k) := by
  refine ⟨k-1,by omega,?_,?_⟩
  · have e := shortcutIterate_add_pow 2 39 (144*k)
    rw [show 615+576*(k-1)=39+2^2*(144*k) by omega,e,
      show shortcutStep^[2] 39=89 by decide,show shortcutSlope 2 39=9 by decide]; omega
  · rwa [show 615+576*(k-1)=39+576*k by omega]

private def row : RequestRay := ⟨615,576,154,144⟩

private theorem genuine {B : ℕ} (witness : oorWitness B) : S B := by
  obtain ⟨a,eq,_,alive⟩ := witness
  have mem : row ∈ paperRequests := by
    change row ∈ initialRequests ++ chunks.flatMap decodeChunk
    exact List.mem_append_left _ (by decide +kernel)
  let n := source row a
  have pos : 0 < n := by dsimp [n,source,row]; omega
  have enough : n.log2+1 ≤ n.size := Nat.lt_size.mpr (Nat.log2_self_le pos.ne')
  have live : FullHorizonOccupancy.Live n :=
    ⟨pos, fun i hi => alive i (hi.trans enough)⟩
  have sparse : S (parent row a) :=
    sparse_of_request mem (by decide +kernel) (by dsimp [row,parent]; omega)
      (SymmetricShare.live_no_drops live)
  rw [eq]; exact sparse

private theorem iter_pos (j x : ℕ) (hx : 0 < x) : 0 < shortcutStep^[j] x := by
  induction j generalizing x with
  | zero => simpa using hx
  | succ j ih =>
    rw [iterate_succ_apply]; apply ih
    by_cases h : Even x
    · rw [shortcutStep,if_pos h]; rw [Nat.even_iff] at h; omega
    · rw [shortcutStep,if_neg h]; omega

private theorem price_of (g N Z Y w B : ℕ) (nform : N=2*(g+24)) (hB : 1 ≤ B)
    (target : shortcutStep^[g] Z = 9*B-1) (fz : Z+1=3^N*w) (fy : Y+1=2^N*w) :
    196609*Y < B := by
  have init := half_bound g Z
  rw [target] at init
  have h1 : 2^g*(9*B-1) + 2^g*1 = 2^g*(9*B) := by
    rw [← mul_add, Nat.sub_add_cancel (by omega : 1 ≤ 9*B)]
  have h2 : 1 ≤ 2^g := Nat.one_le_two_pow
  have ineq : Z+1 ≤ 2^g*(9*B) := by omega
  have credit := Nat.mul_le_mul_right w (reserve g)
  rw [← nform] at credit
  have e1 : 2^N*2^(g+24)*w = 2^g*(2^24*(Y+1)) := by rw [fy, pow_add]; ring
  rw [e1, ← fz] at credit
  have small := Nat.le_of_mul_le_mul_left (credit.trans ineq) (by positivity : 0 < 2^g)
  have e24 : (2:ℕ)^24 = 16777216 := by norm_num
  rw [e24] at small; omega

private theorem sizes (H N g t B : ℕ) (cap : g ≤ 6*(H+4)) (nform : N = 2*(g+24))
    (shape : 27*B+2=16*t) (lo : 2^(4*(H+N)+100) ≤ t)
    (hi : t < 2*2^(4*(H+N)+100)*3^(H+N+5)) :
    2^(4*H+99) ≤ B ∧ B < 2^(78*H+687) ∧ g+N ≤ 18*H+120 ∧ g+N ≤ B.log2+1 ∧
      81 ≤ B.log2+1 := by
  have twoL : 2^(4*(H+N)+100) = 2*2^(4*(H+N)+99) := by ring
  have lo2 := lo
  rw [twoL] at lo2
  have one : 1 ≤ 2^(4*(H+N)+99) := Nat.one_le_two_pow
  have lowB : 2^(4*(H+N)+99) ≤ B := by omega
  have Bne : B ≠ 0 := by omega
  have bits : 4*(H+N)+99 ≤ B.log2 := (Nat.le_log2 Bne).mpr lowB
  have lowH : 2^(4*H+99) ≤ B := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lowB
  have three : 3^(H+N+5) ≤ 2^(2*(H+N+5)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have e : 2*2^(4*(H+N)+100)*2^(2*(H+N+5)) = 2^(4*(H+N)+100+2*(H+N+5)+1) := by ring
  have le1 : 2*2^(4*(H+N)+100)*3^(H+N+5) ≤ 2^(4*(H+N)+100+2*(H+N+5)+1) := by
    rw [← e]; exact Nat.mul_le_mul_left _ three
  have le2 : 2^(4*(H+N)+100+2*(H+N+5)+1) ≤ 2^(78*H+687) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have Bt : B < t := by omega
  exact ⟨lowH, Bt.trans (hi.trans_le (le1.trans le2)), by omega, by omega, by omega⟩

private theorem not_r4 (k Y D B : ℕ) (hB : B = 10+144*k) (yp : 0 < Y) (price : 196609*Y ≤ B)
    (Dlog : D ≤ B.log2+1) (reach : shortcutStep^[D] Y = 9*B-1) (bits81 : 81 ≤ B.log2+1)
    (pos81 : 0 < shortcutStep^[81] B) (lab : 196609*shortcutStep^[81] B ≤ B) :
    ¬ TriplingFullHorizonResidual.Residual4 B := by
  subst hB
  have fwd := (ResistantTwoBlockNative.forwardCheck_true _ _).mpr ⟨81, bits81, pos81, lab⟩
  have anc := (TriplingShortAncestorResidual.shortAncestor_iff _ _).mpr
    ⟨Y, D, yp, price, Dlog, reach⟩
  have ext : TriplingShortAncestorResidual.extended k = true := by
    show (TriplingExactWordDecision.improved k ||
      (ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) &&
        TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1))) = true
    simp only [fwd, anc, Bool.and_self, Bool.or_true]
  have yes : TriplingFullHorizonResidual.test4 k = true := by
    show ((TriplingShortAncestorResidual.extended k || TriplingSymmetricResidual.pairSearch k) ||
      TriplingFullHorizonResidual.fullPair k) = true
    simp only [ext, Bool.true_or]
  intro h
  have h' : TriplingFullHorizonResidual.test4 ((10+144*k)/144) = false := h
  rw [show (10+144*k)/144 = k by omega, yes] at h'
  exact absurd h' (by decide)

private theorem contact (H r L k t B : ℕ) (hL : 4*H+100 ≤ L) (hk : k = 3^H*r)
    (ht0 : t = 17+3^(H+5)*r) (hB : B = 10+144*k) (div : 2^L ∣ t) :
    (∀ y i g : ℕ, i ≤ H → g ≤ H → 6*y ≤ B →
      shortcutStep^[i] (shortcutStep^[3] (9*B-1)) ≠ shortcutStep^[g] y) ∧
    (∀ c y i g : ℕ, 0<c → c ≤ B → c%9=1 → (y=c ∨ y=9*c-1) → i ≤ H → g ≤ H →
      shortcutStep^[i] (shortcutStep^[3] (9*B-1)) = shortcutStep^[g] y → c=B ∧ y=9*B-1) := by
  have ht : t = 17+243*k := by rw [ht0, hk, pow_add]; ring
  have tpos : 0 < t := by omega
  have lo : 2^L ≤ t := Nat.le_of_dvd tpos div
  have pH : 2^(H+2) ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at pH
  have hp : 0<(2:ℕ)^H := by positivity
  have p10 : 2^10 ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by omega)
  have large : 2*2^H<t := by omega
  have strong : 1024 ≤ t := by omega
  have shape : 27*B+2=16*t := by omega
  have hR : (t:ℤ)=17+3^(H+5)*(r:ℤ) := by exact_mod_cast ht0
  have early : shortcutStep^[3] (9*B-1)=6*t-1 := by rw [hB, ht]; exact upper_at k
  have target (i g' y : ℕ) (ih : i ≤ H)
      (meet : shortcutStep^[i] (shortcutStep^[3] (9*B-1))=shortcutStep^[g'] y) :
      (2:ℤ)^i*(step^[g'] (y:ℤ)+1)=6*(t:ℤ)*3^i := by
    obtain ⟨u,eu⟩ := div
    have hL' : i ≤ L := by omega
    have hu : 0<u := by by_contra! h; rw [show u=0 by omega,mul_zero] at eu; omega
    rw [early,show 6*t-1=2^L*(6*u)-1 by rw [eu]; ring_nf,
      tower_prefix _ _ _ hL' (by omega)] at meet
    rw [cast_iter,←meet]
    have pos : 0<3^i*(2^(L-i)*(6*u)) := by positivity
    have eq : 2^i*(3^i*(2^(L-i)*(6*u))-1+1)=6*t*3^i := by
      rw [Nat.sub_add_cancel pos]
      calc
        _ = 6*(2^(i+(L-i))*u)*3^i := by rw [pow_add]; ring
        _ = _ := by rw [show i+(L-i)=L by omega,←eu]
    exact_mod_cast eq
  constructor
  · intro y i g' ih gh fee meet
    have h := signed_contact H i g' gh B 0 t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR (by omega)
      (Or.inl (by exact_mod_cast fee)) (target i g' y ih meet)
    omega
  · intro c y i g' hc cb hr arm ih gh meet
    have hg : (y:ℤ)=c ∨ (y:ℤ)=9*c-1 := by rcases arm with h|h <;> omega
    have h := signed_contact H i g' gh B c t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR (by omega)
      (Or.inr ⟨by exact_mod_cast cb,by exact_mod_cast hr,hg⟩) (target i g' y ih meet)
    omega

private theorem cert_word (B Y D : ℕ) (yp : 0 < Y) (price : 196609*Y ≤ B)
    (reach : shortcutStep^[D] Y = 9*B-1)
    (pos81 : 0 < shortcutStep^[81] B) (lab : 196609*shortcutStep^[81] B ≤ B) :
    Word B (D+83) (9*B-1) B := by
  have w1 : Word B D (9*B-1) Y := by
    have h := word_reverse (word_forward B D Y); rwa [reach] at h
  have w2 : Word B 1 Y 1 :=
    Word.cons (Or.inr (Or.inr ⟨Y,yp,price,Or.inl ⟨rfl,rfl⟩⟩)) (Word.nil 1)
  have w3 : Word B 1 1 (shortcutStep^[81] B) :=
    Word.cons (Or.inr (Or.inr ⟨_,pos81,lab,Or.inr ⟨rfl,rfl⟩⟩)) (Word.nil _)
  have w4 : Word B 81 (shortcutStep^[81] B) B := word_reverse (word_forward B 81 B)
  have cert := word_append w1 (word_append w2 (word_append w3 w4))
  rwa [show D+(1+(1+81)) = D+83 by omega] at cert

private lemma nine_sub (k : ℕ) : 9*(10+144*k)-1 = 89+1296*k := by omega

/-- The direct receiver: `Y > 0`, `196609*Y < B`, `T^(g+N) Y = 9B-1`. -/
private theorem receiver (H g z r N k B : ℕ) (nform : N = 2*(g+24)) (hB : B = 10+144*k)
    (hk : k = 3^H*r) (hk1 : 1 ≤ k)
    (F : ∀ s : ℕ, shortcutStep^[g] (z+2^g*s) = 89+3^(H+4)*s)
    (cong : 3^N ∣ z+1+2^(g+3+1)*r) :
    ∃ Y, 0 < Y ∧ 196609*Y < B ∧ shortcutStep^[g+N] Y = 9*B-1 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = z+2^(g+4)*r := ⟨_, rfl⟩
  have eq : shortcutStep^[g] Z = 9*B-1 := by
    rw [hZ, pow_add, mul_assoc, F]
    have s : 3^(H+4)*(2^4*r) = 1296*k := by rw [hk, pow_add]; ring
    rw [s, hB, nine_sub]
  obtain ⟨w,hw⟩ := cong
  rw [show g+3+1=g+4 by omega] at hw
  have f : Z+1=3^N*w := by omega
  have wp : 0 < w := by
    by_contra! h; rw [show w=0 by omega,mul_zero] at f; omega
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^N*w-1 := ⟨_, rfl⟩
  have pN : 2^1 ≤ 2^N := Nat.pow_le_pow_right (by decide) (by omega)
  have cmp : 2^N*1 ≤ 2^N*w := Nat.mul_le_mul_left _ wp
  have yPos : 0 < Y := by omega
  have ySize : Y+1=2^N*w := by omega
  have towerY : shortcutStep^[N] Y=Z := by
    rw [hY, tower _ _ wp]; omega
  have reach : shortcutStep^[g+N] Y = 9*B-1 := by rw [iterate_add_apply,towerY,eq]
  have price := price_of g N Z Y w B nform (by omega) eq f ySize
  exact ⟨Y, yPos, price, reach⟩

set_option maxHeartbeats 16000000 in
/-- The logarithmic signed-word threshold with direct literal-horizon receivers. -/
theorem logarithmic_signed_threshold (H : ℕ) :
    ∃ k Y D B : ℕ, B = 10+144*k ∧ TriplingMersenneSupport.S B ∧
      2^(4*H+99) ≤ B ∧ B < 2^(78*H+687) ∧
      0 < Y ∧ D ≤ 18*H+120 ∧ D ≤ B.log2+1 ∧ 196609*Y < B ∧
      shortcutStep^[D] Y = 9*B-1 ∧
      0 < shortcutStep^[81] B ∧ 196609*shortcutStep^[81] B < B ∧
      ¬ TriplingFullHorizonResidual.Residual4 B ∧
      (∀ w : ℕ, 3*w+3 ≤ H → ¬ Word B w (9*B-1) B ∧ ¬ Word B w B (9*B-1)) ∧
      Word B (D+83) (9*B-1) B := by
  obtain ⟨g,z,cap,zp,F⟩ :=
    TriplingSparseUpperReceiver.inverse_prefix (H+4) 89 (by decide) (by decide)
  obtain ⟨N, nform⟩ : ∃ N, N = 2*(g+24) := ⟨_, rfl⟩
  obtain ⟨r,div,lo,hi,cong⟩ := TriplingSparseUpperReceiver.choose_parameter H (g+3) z N
  change 2^(4*(H+N)+100) ∣ 17+3^(H+5)*r at div
  change 2^(4*(H+N)+100) ≤ 17+3^(H+5)*r at lo
  change 17+3^(H+5)*r < 2*2^(4*(H+N)+100)*3^(H+N+5) at hi
  change 3^N ∣ z+1+2^(g+3+1)*r at cong
  obtain ⟨k, hk⟩ : ∃ k, k = 3^H*r := ⟨_, rfl⟩
  obtain ⟨t, ht0⟩ : ∃ t, t = 17+3^(H+5)*r := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 10+144*k := ⟨_, rfl⟩
  rw [← ht0] at div lo hi
  obtain ⟨L, hL⟩ : ∃ L, L = 4*(H+N)+100 := ⟨_, rfl⟩
  rw [← hL] at div
  have ht : t = 17+243*k := by rw [ht0, hk, pow_add]; ring
  have lo' : 2^10 ≤ t := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lo
  have hk1 : 1 ≤ k := by omega
  have shape : 27*B+2=16*t := by omega
  have div77 : 2^77 ∣ t := dvd_trans (pow_dvd_pow _ (by omega : 77 ≤ L)) div
  -- the direct receiver
  obtain ⟨Y, yPos, price, reach⟩ := receiver H g z r N k B nform hB hk hk1 F cong
  -- source survival and the lower paid iterate
  have member : TriplingMersenneSupport.S B := by
    rw [hB]; exact genuine (certificate k hk1 (survives (H+N) k t ht (by rw [← hL]; exact div) hi))
  have lab := TriplingSparseLowerLabel.first_label B t shape div77
  have pos81 : 0 < shortcutStep^[81] B := iter_pos 81 B (by omega)
  obtain ⟨lowH, upB, Dcap, Dlog, b81⟩ := sizes H N g t B cap nform shape lo hi
  have notR4 := not_r4 k Y (g+N) B hB yPos price.le Dlog reach b81 pos81 lab.1.le
  obtain ⟨cheap, onlySelf⟩ := contact H r L k t B (by omega) hk ht0 hB div
  have lower := @no_short_word B H (by omega) (by omega) cheap onlySelf
  have cert := cert_word B Y (g+N) yPos price.le reach pos81 lab.1.le
  refine ⟨k,Y,g+N,B,hB,member,lowH,upB,yPos,Dcap,Dlog,price,reach,pos81,lab.1,notR4,?_,cert⟩
  intro w' hw'
  exact ⟨fun word => lower word rfl 0 0 rfl (by omega) (by omega),
    fun word => lower (word_reverse word) rfl 0 0 rfl (by omega) (by omega)⟩

end CollatzConjecture.LogarithmicSignedReceivers
