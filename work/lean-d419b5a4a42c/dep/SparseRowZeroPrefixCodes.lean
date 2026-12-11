import Collatz.Community.Ledger.MonksWords
import Mathlib.Data.Nat.Bitwise

/-!
# Distinguishable noncontracting parity seeds on the zero request row

Every word starts with the six shortcut parities of 39, a run of 48+v
odd letters and one even delimiter. Four-letter blocks encode each of
64 tag bits. All prefixes are noncontracting and the final slope exceeds
the dyadic denominator by a factor of at least 2^24. A common input
determines both the marker position and every tag bit at unequal lengths.
-/
namespace CollatzConjecture.SparseRowZeroPrefixCodes

open Function Monks
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private def bits (tag : Fin (2^64)) (i : Fin 64) : Bool := tag.val.testBit i.val

private theorem bits_injective : Function.Injective bits := by
  intro a b eqn
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < 64
  · exact congrFun eqn ⟨i,low⟩
  · have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ i)
    rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le pow),Nat.testBit_eq_false_of_lt (b.isLt.trans_le pow)]

private def initial : List Bool := [true,true,true,false,true,true]
private def marker : List Bool := List.replicate 48 true ++ [false]
private def block (b : Bool) : List Bool := [true,true,true,b]
private def blocks : List Bool → List Bool
  | [] => []
  | b::bs => block b ++ blocks bs

/-- The requested chronological parity word, with true denoting an odd input. -/
def word (p v : ℕ) (tag : Fin (2^64)) : List Bool :=
  initial ++ (List.replicate v true ++ (marker ++
    (blocks (List.ofFn (bits tag)) ++ List.replicate (p-(311+v)) true)))

private theorem blocks_len (bs : List Bool) : (blocks bs).length=4*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [blocks,List.length_append,ih,List.length_cons];change 4+_=4*(_+1);omega

theorem word_length {p v : ℕ} (room : 311+v ≤ p) (tag : Fin (2^64)) : (word p v tag).length=p := by
  simp only [word,List.length_append,List.length_replicate,blocks_len,List.length_ofFn]
  change 6+(v+(49+(4*64+(p-(311+v)))))=p
  omega

private def Safe (w : List Bool) := ∀ i ≤ w.length, 2^i ≤ 3^(oddCount (w.take i))
private def Gain (w : List Bool) (k : ℕ) := 2^(w.length+k) ≤ 3^(oddCount w)

private theorem small_check {w : List Bool}
    (h : ∀ j : Fin (w.length+1), 2^j.val ≤ 3^(oddCount (w.take j.val))) : Safe w :=
  fun i hi => h ⟨i,by omega⟩

private theorem safe_append {u v : List Bool} (a : Safe u) (b : Safe v) : Safe (u++v) := by
  intro i hi
  by_cases left : i ≤ u.length
  · rw [List.take_append_of_le_length left];exact a i left
  · have right : u.length ≤ i := by omega
    have k : i-u.length ≤ v.length := by rw [List.length_append] at hi;omega
    have x:=a u.length le_rfl
    rw [List.take_length] at x
    have q:=Nat.mul_le_mul x (b _ k)
    rw [←pow_add,←pow_add] at q
    rw [List.take_append,List.take_of_length_le right,oddCount_append]
    simpa only [Nat.add_sub_of_le right] using q

private theorem gain_zero {w : List Bool} (s : Safe w) : Gain w 0 := by
  simpa only [Gain,Nat.add_zero,List.take_length] using s w.length le_rfl

private theorem gain_append {u v : List Bool} {a b : ℕ} (hu : Gain u a) (hv : Gain v b) :
    Gain (u++v) (a+b) := by
  unfold Gain at *
  rw [List.length_append,oddCount_append,show u.length+v.length+(a+b)=(u.length+a)+(v.length+b) by omega,
    pow_add 2 (u.length+a),pow_add 3 (oddCount u)]
  exact Nat.mul_le_mul hu hv

private theorem ones_safe (v : ℕ) : Safe (List.replicate v true) := by
  induction v with
  | zero => exact small_check (by decide)
  | succ n ih =>
    rw [List.replicate_succ]
    exact safe_append (u:=[true]) (small_check (by decide)) ih

private theorem blocks_safe (bs : List Bool) : Safe (blocks bs) := by
  induction bs with
  | nil => exact small_check (by decide)
  | cons b bs ih =>
    exact safe_append (u:=block b) (by cases b  <;> exact small_check (by decide)) ih

private theorem word_properties (p v : ℕ) (tag : Fin (2^64)) : Safe (word p v tag) ∧ Gain (word p v tag) 24 := by
  have start : Safe initial := small_check (by decide +kernel)
  have mid : Safe marker := small_check (by decide +kernel)
  have burst : Gain marker 24 := by unfold Gain;decide +kernel
  let data:=blocks (List.ofFn (bits tag))
  let pad:=List.replicate (p-(311+v)) true
  let rest:=data++pad
  let run:=List.replicate v true
  have sr : Safe rest := @safe_append data pad (blocks_safe _) (ones_safe _)
  have sm : Safe (marker++rest) := @safe_append marker rest mid sr
  have so : Safe (run++(marker++rest)) := @safe_append run (marker++rest) (ones_safe v) sm
  have gm : Gain (marker++rest) 24 := @gain_append marker rest 24 0 burst (@gain_zero rest sr)
  have go : Gain (run++(marker++rest)) 24 :=
    @gain_append run (marker++rest) 0 24 (@gain_zero run (ones_safe v)) gm
  exact ⟨@safe_append initial (run++(marker++rest)) start so,
    @gain_append initial (run++(marker++rest)) 0 24 (@gain_zero initial start) go⟩

private def Compatible (w : List Bool) (a : ℕ) : Prop :=
  3^(oddCount w)*a+correction w ≡ 0 [MOD 2^w.length]

private theorem solve {a q : ℕ} (co : a.Coprime q) (b : ℕ) : ∃ x, a*x ≡ b [MOD q] := by
  let z:=Nat.chineseRemainder co 0 b
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp z.prop.1
  exact ⟨x,hx ▸ z.prop.2⟩

private theorem seed_exists (w : List Bool) : ∃ a < 2^w.length, Compatible w a := by
  let q:=2^w.length
  let c:=correction w
  let A:=3^(oddCount w)
  have qp : 0 < q := by dsimp only [q];positivity
  obtain ⟨z,hz⟩ := solve ((by decide : Nat.Coprime 3 2).pow (oddCount w) w.length) ((q-1)*c)
  have aa : A*(z%q) ≡ A*z [MOD q] := (Nat.mod_modEq _ _).mul_left A
  have cancel : (q-1)*c+c=q*c := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  refine ⟨z%q,Nat.mod_lt _ qp,?_⟩
  change A*(z%q)+c ≡ 0 [MOD q]
  have d := (aa.trans hz).add_right c
  rw [cancel] at d
  exact d.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))

/-- A representative of the dyadic residue class of the entire coded word. -/
noncomputable def seed (p v : ℕ) (tag : Fin (2^64)) := Classical.choose (seed_exists (word p v tag))

private theorem seed_choice (p v : ℕ) (tag : Fin (2^64)) :
    seed p v tag < 2^(word p v tag).length ∧ Compatible (word p v tag) (seed p v tag) :=
  Classical.choose_spec (seed_exists _)

private theorem readable {p v x : ℕ} {tag : Fin (2^64)} (room : 311+v ≤ p)
    (hx : x ≡ seed p v tag [MOD 2^p]) : ∃ z, Path (word p v tag) x z := by
  let w:=word p v tag
  have wl : w.length=p := word_length room tag
  have matchSeed := (seed_choice p v tag).2
  change 3^(oddCount w)*seed p v tag+correction w ≡ 0 [MOD 2^w.length] at matchSeed
  have same : x ≡ seed p v tag [MOD 2^w.length] := by simpa only [wl] using hx
  have eqn := (((same.mul_left (3^(oddCount w))).add_right (correction w)).trans matchSeed)
  obtain ⟨z,hz⟩ := Nat.modEq_zero_iff_dvd.mp eqn
  refine ⟨z,path_of_equation w x z ?_ hz⟩
  by_contra! zero
  have xz : x=0 := by omega
  obtain ⟨u,hu⟩ : ∃ u, w=true::u := ⟨_,rfl⟩
  rw [xz,Nat.mul_zero,Nat.zero_add,hu,correction,List.length_cons,pow_succ] at hz
  have odd : Odd (3^oddCount u) := (by decide : Odd 3).pow
  obtain ⟨k,hk⟩ := odd
  have factor : 2^u.length*2*z=2*(2^u.length*z) := by ring
  rw [factor,hk] at hz
  omega

private theorem slope_of_path {w : List Bool} {x z : ℕ} (h : Path w x z) :
    shortcutSlope w.length x=3^(oddCount w) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => rw [List.length_cons,shortcutSlope,ite_eq_left h.1,shortcutStep,ite_eq_left h.1,one_mul,ih h.2];rfl
    | true => rw [List.length_cons,shortcutSlope,ite_eq_right h.1,shortcutStep,ite_eq_right h.1,ih h.2,oddCount,pow_succ,mul_comm]

private theorem initial_residue {x z : ℕ} (h : Path initial x z) : x ≡ 39 [MOD 64] := by
  have e:=h.equation
  change 243*x+251=64*z at e
  apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 64 243=1)
  exact Nat.ModEq.add_right_cancel' 251 ((Nat.modEq_zero_iff_dvd.mpr ⟨z,e⟩).trans (by decide))

/-- The direct input to the full-horizon lift. The seed has the prescribed
row-zero residue and every prefix meets its physical slope bound. -/
theorem seed_spec {p v : ℕ} (room : 361+19*v ≤ p) (tag : Fin (2^64)) :
    seed p v tag < 2^p ∧ seed p v tag ≡ 39 [MOD 64] ∧
    (∀ i ≤ p, 2^i ≤ shortcutSlope i (seed p v tag)) ∧ 2^(p+24) ≤ shortcutSlope p (seed p v tag) := by
  have small : 311+v ≤ p := by omega
  let w:=word p v tag
  have len : w.length=p := word_length small tag
  obtain ⟨z,run⟩ := readable (tag:=tag) small (Nat.ModEq.refl (seed p v tag))
  have bounded := (seed_choice p v tag).1
  change seed p v tag < 2^w.length at bounded
  rw [len] at bounded
  obtain ⟨y,head,_⟩ := (path_append_iff initial _ _ _).mp run
  obtain ⟨safe,gain⟩ := word_properties p v tag
  refine ⟨bounded,initial_residue head,?_,?_⟩
  · intro i lim
    change Path w (seed p v tag) z at run
    have eq := List.take_append_drop i w
    have split := (path_append_iff (w.take i) (w.drop i) _ _).mp (eq.symm ▸ run)
    obtain ⟨y,h,_⟩ := split
    have slope := slope_of_path h
    have il : i ≤ w.length := by omega
    rw [List.length_take_of_le il] at slope
    rw [slope]
    exact safe i il
  · change 2^(w.length+24) ≤ 3^oddCount w at gain
    have slope := slope_of_path run
    change shortcutSlope w.length (seed p v tag)=3^oddCount w at slope
    rw [len] at gain slope
    exact gain.trans_eq slope.symm

private theorem after {w u : List Bool} {x z : ℕ} (h : Path (w++u) x z) :
    Path u (shortcutStep^[w.length] x) z := by
  obtain ⟨a,head,tail⟩ := (path_append_iff w u x z).mp h
  exact head.iterate ▸ tail

private theorem after_one {b : Bool} {w : List Bool} {x z : ℕ} (h : Path (b::w) x z) :
    Path w (shortcutStep x) z := by
  cases b with
  | false => rw [shortcutStep,ite_eq_left h.1];exact h.2
  | true => rw [shortcutStep,ite_eq_right h.1];exact h.2

private theorem same_letter {b c : Bool} {w u : List Bool} {x y z : ℕ}
    (a : Path (b::w) x y) (d : Path (c::u) x z) : b=c := by
  cases b  <;> cases c
  · rfl
  · exact False.elim (d.1 a.1)
  · exact False.elim (a.1 d.1)
  · rfl

private theorem marker_agrees {i j x y z : ℕ} {w u : List Bool}
    (a : Path (List.replicate i true ++ false::w) x y)
    (b : Path (List.replicate j true ++ false::u) x z) : i=j := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.replicate_succ,List.cons_append] at b
      exact False.elim (b.1 a.1)
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append] at a
    cases j with
    | zero => exact False.elim (a.1 b.1)
    | succ j =>
      rw [List.replicate_succ,List.cons_append] at b
      exact congrArg Nat.succ (ih (after_one a) (after_one b))

private theorem blocks_agree {l r u w : List Bool} {x y z : ℕ} (len : l.length=r.length)
    (a : Path (blocks l++u) x y) (b : Path (blocks r++w) x z) : l=r := by
  induction l generalizing r x with
  | nil => simpa using len.symm
  | cons d l ih =>
    cases r with
    | nil => simp at len
    | cons e r =>
      have a' : Path (d::(blocks l++u)) (shortcutStep^[3] x) y :=
        after (w:=[true,true,true]) (by simpa only [blocks,block,List.cons_append,List.nil_append] using a)
      have b' : Path (e::(blocks r++w)) (shortcutStep^[3] x) z :=
        after (w:=[true,true,true]) (by simpa only [blocks,block,List.cons_append,List.nil_append] using b)
      exact congrArg₂ List.cons (same_letter a' b') (ih (by simpa using len) (after_one a') (after_one b'))

private theorem standardized (p v : ℕ) (tag : Fin (2^64)) :
    word p v tag=initial ++ (List.replicate (v+48) true ++ false ::
      (blocks (List.ofFn (bits tag)) ++ List.replicate (p-(311+v)) true)) := by
  simp [word,marker,List.replicate_add,List.append_assoc]

/-- The copies occupy disjoint dyadic cylinders for differing marker positions
or tag values, even if their padded words have different lengths. -/
theorem separate {p v p' v' x : ℕ} {tag tag' : Fin (2^64)}
    (room : 361+19*v ≤ p) (room' : 361+19*v' ≤ p')
    (left : x ≡ seed p v tag [MOD 2^p]) (right : x ≡ seed p' v' tag' [MOD 2^p']) :
    v=v' ∧ tag=tag' := by
  obtain ⟨y,a⟩ := readable (by omega : 311+v ≤ p) left
  obtain ⟨z,b⟩ := readable (by omega : 311+v' ≤ p') right
  rw [standardized] at a b
  have af:=after a
  have bf:=after b
  have mark:=marker_agrees af bf
  have vv : v=v' := by omega
  subst v'
  have ta:=after_one (after af)
  have tb:=after_one (after bf)
  have keys := blocks_agree (by simp only [List.length_ofFn]) ta tb
  exact ⟨rfl,bits_injective (List.ofFn_inj.mp keys)⟩

/-- All 2^64 indexed tags give distinct low-bit seeds, and hence distinct
parity words of the requested length. -/
theorem seed_injective {p v : ℕ} (room : 361+19*v ≤ p) : Function.Injective (seed p v) := by
  intro a b equal
  exact (separate room room (Nat.ModEq.refl (seed p v a)) (equal ▸ Nat.ModEq.refl (seed p v a))).2

theorem word_injective {p v : ℕ} (room : 361+19*v ≤ p) : Function.Injective (word p v) := by
  intro a b equal
  exact seed_injective room (congrArg (fun w => Classical.choose (seed_exists w)) equal)

#print axioms seed_spec
#print axioms separate
#print axioms word_injective
end CollatzConjecture.SparseRowZeroPrefixCodes
