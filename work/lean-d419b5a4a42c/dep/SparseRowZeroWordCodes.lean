import Collatz.Community.Ledger.SparseRowZeroPrefixCodes

/-!
# A self-delimiting parity code for arbitrary ordered lists on the zero row

The first six parities identify the row, and 48 odd letters followed by one
even letter supply the slope reserve. The next 64 four-letter blocks carry
the tag. Each input letter then uses two blocks, marked by a true flag and
the letter itself. A false flag ends the list before the odd padding. Thus
an integer following two codes determines both ordered lists and both tags
even when the padded lengths are different.
-/

namespace CollatzConjecture.SparseRowZeroWordCodes

open Function Monks SparseRowZeroPrefixCodes
open private bits bits_injective initial marker block blocks blocks_len
  Safe Gain small_check safe_append gain_zero gain_append ones_safe blocks_safe
  Compatible seed_exists slope_of_path initial_residue after same_letter blocks_agree
  from Collatz.Community.Ledger.SparseRowZeroPrefixCodes

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def flags : List Bool → List Bool
  | [] => [false]
  | b::w => true::b::flags w

private theorem flags_length (w : List Bool) : (flags w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [flags,List.length_cons,ih];omega

/-- The full physical parity code, in chronological order. -/
def parities (p : ℕ) (w : List Bool) (tag : Fin (2^64)) : List Bool :=
  initial ++ (marker ++ (blocks (List.ofFn (bits tag)) ++
    (blocks (flags w) ++ List.replicate (p-(315+8*w.length)) true)))

theorem parities_length {p : ℕ} {w : List Bool} (room : 315+8*w.length ≤ p)
    (tag : Fin (2^64)) : (parities p w tag).length=p := by
  simp only [parities,List.length_append,List.length_replicate,blocks_len,flags_length,List.length_ofFn]
  change 6+(49+(4*64+(4*(2*w.length+1)+(p-(315+8*w.length)))))=p
  omega

private theorem masses (p : ℕ) (w : List Bool) (tag : Fin (2^64)) :
    Safe (parities p w tag) ∧ Gain (parities p w tag) 24 := by
  let keys:=blocks (List.ofFn (bits tag))
  let data:=blocks (flags w)
  let pad:=List.replicate (p-(315+8*w.length)) true
  let rest:=keys++(data++pad)
  have start : Safe initial := small_check (by decide +kernel)
  have mid : Safe marker := small_check (by decide +kernel)
  have burst : Gain marker 24 := by unfold Gain;decide +kernel
  have sd : Safe (data++pad) := @safe_append data pad (blocks_safe _) (ones_safe _)
  have sr : Safe rest := @safe_append keys (data++pad) (blocks_safe _) sd
  have sm : Safe (marker++rest) := @safe_append marker rest mid sr
  have gm : Gain (marker++rest) 24 := @gain_append marker rest 24 0 burst (@gain_zero rest sr)
  exact ⟨@safe_append initial (marker++rest) start sm,
    @gain_append initial (marker++rest) 0 24 (@gain_zero initial start) gm⟩

/-- A canonical low-bit representative for an ordered input list and tag. -/
noncomputable def seed (p : ℕ) (w : List Bool) (tag : Fin (2^64)) : ℕ :=
  Classical.choose (seed_exists (parities p w tag))

private theorem seed_choice (p : ℕ) (w : List Bool) (tag : Fin (2^64)) :
    seed p w tag < 2^(parities p w tag).length ∧ Compatible (parities p w tag) (seed p w tag) :=
  Classical.choose_spec (seed_exists _)

private theorem read {p x : ℕ} {w : List Bool} {tag : Fin (2^64)}
    (room : 315+8*w.length ≤ p) (hx : x ≡ seed p w tag [MOD 2^p]) :
    ∃ z, Path (parities p w tag) x z := by
  let c:=parities p w tag
  have len : c.length=p := parities_length room tag
  have hit := (seed_choice p w tag).2
  change 3^(oddCount c)*seed p w tag+correction c ≡ 0 [MOD 2^c.length] at hit
  have same : x ≡ seed p w tag [MOD 2^c.length] := by simpa only [len] using hx
  obtain ⟨z,eqn⟩ := Nat.modEq_zero_iff_dvd.mp
    (((same.mul_left (3^(oddCount c))).add_right (correction c)).trans hit)
  refine ⟨z,path_of_equation c x z ?_ eqn⟩
  by_contra! zero
  obtain ⟨u,hu⟩ : ∃ u, c=true::u := ⟨_,rfl⟩
  rw [show x=0 by omega,Nat.mul_zero,Nat.zero_add,hu,correction,List.length_cons,pow_succ] at eqn
  obtain ⟨k,hk⟩ := (show Odd (3^oddCount u) from (by decide : Odd 3).pow)
  rw [show 2^u.length*2*z=2*(2^u.length*z) by ring,hk] at eqn
  omega

/-- This seed meets each of the four numerical hypotheses for the reverse
lift. The bound applies to every ordered Boolean list, including the empty list. -/
theorem seed_spec {p : ℕ} {w : List Bool} (room : 320+8*w.length ≤ p) (tag : Fin (2^64)) :
    seed p w tag < 2^p ∧ seed p w tag ≡ 39 [MOD 64] ∧
    (∀ i ≤ p, 2^i ≤ shortcutSlope i (seed p w tag)) ∧ 2^(p+24) ≤ shortcutSlope p (seed p w tag) := by
  have small : 315+8*w.length ≤ p := by omega
  let c:=parities p w tag
  have len : c.length=p := parities_length small tag
  obtain ⟨z,run⟩ := read (tag:=tag) small (Nat.ModEq.refl (seed p w tag))
  have bounded := (seed_choice p w tag).1
  change seed p w tag < 2^c.length at bounded
  rw [len] at bounded
  obtain ⟨_,head,_⟩ := (path_append_iff initial _ _ _).mp run
  obtain ⟨safe,gain⟩ := masses p w tag
  refine ⟨bounded,initial_residue head,?_,?_⟩
  · intro i il
    change Path c (seed p w tag) z at run
    have lim : i ≤ c.length := by omega
    have eqn := List.take_append_drop i c
    obtain ⟨_,h,_⟩ := (path_append_iff (c.take i) (c.drop i) _ _).mp (eqn.symm ▸ run)
    have slope := slope_of_path h
    rw [List.length_take_of_le lim] at slope
    rw [slope]
    exact safe i lim
  · change 2^(c.length+24) ≤ 3^oddCount c at gain
    have slope := slope_of_path run
    change shortcutSlope c.length (seed p w tag)=3^oddCount c at slope
    rw [len] at gain slope
    exact gain.trans_eq slope.symm

private theorem block_bit {b d : Bool} {l r : List Bool} {x y z : ℕ}
    (a : Path (block b++l) x y) (q : Path (block d++r) x z) : b=d := by
  have first : Path (b::l) (shortcutStep^[3] x) y := after (w:=[true,true,true]) a
  have second : Path (d::r) (shortcutStep^[3] x) z := after (w:=[true,true,true]) q
  exact same_letter first second

private theorem decode_flags {w w' l r : List Bool} {x y z : ℕ}
    (a : Path (blocks (flags w)++l) x y) (b : Path (blocks (flags w')++r) x z) : w=w' := by
  induction w generalizing w' x with
  | nil =>
    cases w' with
    | nil => rfl
    | cons e s => exact False.elim (Bool.false_ne_true (@block_bit false true _ _ _ _ _ a b))
  | cons d s ih =>
    cases w' with
    | nil => exact False.elim (Bool.noConfusion (@block_bit true false _ _ _ _ _ a b))
    | cons e u =>
      have a' : Path (block d++(blocks (flags s)++l)) (shortcutStep^[4] x) y :=
        after (w:=block true) a
      have b' : Path (block e++(blocks (flags u)++r)) (shortcutStep^[4] x) z :=
        after (w:=block true) b
      have de := block_bit a' b'
      have rem := ih (after (w:=block d) a') (after (w:=block e) b')
      exact congrArg₂ List.cons de rem

/-- One physical input cannot carry two distinct ordered lists or tags,
even if the total parity lengths or the lengths of the two input lists differ. -/
theorem separate {p p' x : ℕ} {w w' : List Bool} {tag tag' : Fin (2^64)}
    (room : 320+8*w.length ≤ p) (room' : 320+8*w'.length ≤ p')
    (left : x ≡ seed p w tag [MOD 2^p]) (right : x ≡ seed p' w' tag' [MOD 2^p']) :
    w=w' ∧ tag=tag' := by
  obtain ⟨y,a⟩ := read (by omega : 315+8*w.length ≤ p) left
  obtain ⟨z,b⟩ := read (by omega : 315+8*w'.length ≤ p') right
  let A:=shortcutStep^[marker.length] (shortcutStep^[initial.length] x)
  have af : Path (blocks (List.ofFn (bits tag)) ++
      (blocks (flags w) ++ List.replicate (p-(315+8*w.length)) true)) A y :=
    after (w:=marker) (after (w:=initial) a)
  have bf : Path (blocks (List.ofFn (bits tag')) ++
      (blocks (flags w') ++ List.replicate (p'-(315+8*w'.length)) true)) A z :=
    after (w:=marker) (after (w:=initial) b)
  have same := blocks_agree (by simp only [List.length_ofFn]) af bf
  have tags := bits_injective (List.ofFn_inj.mp same)
  subst tag'
  exact ⟨decode_flags (after (w:=blocks (List.ofFn (bits tag))) af)
    (after (w:=blocks (List.ofFn (bits tag))) bf),rfl⟩

#print axioms seed_spec
#print axioms separate
end CollatzConjecture.SparseRowZeroWordCodes
