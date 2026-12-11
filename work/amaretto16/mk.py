import sys
cells={'17':(-17,66,-6610311857,2**27*3,71,98,49,76,65),'9':(-9,85,-56061945,2**25,90,115,71,96,65),'4':(-4,99,-63401977,2**16*3**8,104,120,64,80,30)}
sel=sys.argv[1].split(',')
out=[]
out.append('''import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Ledger.TriplingLowerPositiveAffine

/-! Row 314 integer anchors h₀ = -17, -9, -4 (note n-3468577785, Jester4; same pattern as
`Row314OwnOneAnchor51` and `Row314Anchor51PriceAdapter`, note n-f4efef7b7f, Pandoro19).

For each anchor and h = (h₀ mod 2^k) + 2^k z (k = 66, 85, 99), B = 82+288h, the helper
c = 82+288 h_c with h_c = h' + λ(h-h₀) meets B on both arms:
T^l B = T^r c and T^l' (9B-1) = T^r' (9c-1) (affine forms in z, checked by `decide +kernel`).
c ≡ 1 mod 9, c is live (h_c is `Live314`), and c < 2^F B with F = 65 (companion-five Middle
callers at -17, -9) or F = 30 (own-one Shield callers at -4). Hence `Row314CommonRank.Paid`
at every hosted row-314 price weight `ThreeRow314Price.weight L price mult` with
price c · 2^F ≤ price B (rank-generic: the fee facts, Interior.Donors ⇒ price c = 1 and
the caller fee price B = 2^F, enter only as explicit price hypotheses). -/

namespace CollatzConjecture.Row314IntegerAnchors

open ThreeRow224Price (Live)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left,right,head,rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

theorem aff_mod {p q m z : ℕ} (hq : q % m = 0) : (p+q*z) % m = p % m := by
  rw [Nat.add_mod, Nat.mul_mod, hq]; simp

theorem lt_aff {a b c d z : ℕ} (h1 : a < c) (h2 : b ≤ d) : a + b*z < c + d*z :=
  Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right z h2)

theorem row9 (x : ℕ) : (82+288*x) % 9 = 1 := by omega
theorem row288 (x : ℕ) : (82+288*x) % 288 = 82 := by omega

/-- `Live314` depends only on x mod 2^17; these residues pass all three tests. -/
theorem guard_mod {x : ℕ} (hx : x % 131072 = 42319 ∨ x % 131072 = 36871) :
    Row314CommonRank.Guard x := by
  show ¬ _
  rintro (e|e|⟨g,w,eq,_⟩)
  · omega
  · omega
  · obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    rw [hv, Nat.mul_assoc] at eq
    try simp only [Row314SeedContraction.parent] at eq
    omega

theorem live_parent {h : ℕ} (guard : Row314CommonRank.Guard h) : Live (82+288*h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (row288 h)⟩

theorem class_eq {h N a : ℕ} (cls : h % N = a) : h = a + N*(h/N) := by
  have d := Nat.div_add_mod h N
  rw [cls] at d; linarith

theorem scaled_lt {pc pB c B F : ℕ} (lt : c < F * B)
    (scale : pc * F ≤ pB) (pos : 0 < pB) (Bp : 0 < B) : pc * c < pB * B := by
  rcases Nat.eq_zero_or_pos pc with h | h
  · subst h; simpa using Nat.mul_pos pos Bp
  · calc pc * c < pc * (F * B) := Nat.mul_lt_mul_of_pos_left lt h
      _ = (pc * F) * B := by ring
      _ ≤ pB * B := Nat.mul_le_mul_right B scale

theorem order_gen {L mult c B F : ℕ} {price : ℕ → ℕ} (cl : Live c) (cr : c % 288 = 82)
    (bl : Live B) (br : B % 288 = 82) (lt : c < F * B) (Bp : 0 < B)
    (scale : price c * F ≤ price B) (pos : 0 < price B) :
    ThreeRow314Price.weight L price mult c < ThreeRow314Price.weight L price mult B := by
  rw [ThreeRow314Price.at_open314 cl cr, ThreeRow314Price.at_open314 bl br]
  exact scaled_lt lt scale pos Bp
''')
for key in sel:
    h0,k,hp,lam,l1,r1,l2,r2,F=cells[key]
    a=h0%2**k; N=2**k; p=hp+lam*(a-h0); q=lam*N
    Bs,Bt=82+288*a,288*N; cs,ct=82+288*p,288*q
    res=p%131072; assert res in (42319,36871)
    disj = 'Or.inl' if res==42319 else 'Or.inr'
    out.append(f'''
/-! ### Anchor h₀ = {h0}: h ≡ {h0} mod 2^{k}, helper h' = {hp}, λ = {lam}, clocks {l1}/{r1} and {l2}/{r2}, fee 2^{F}. -/
namespace M{key}

abbrev hh (z : ℕ) : ℕ := {a}+{N}*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z
abbrev hc (z : ℕ) : ℕ := {p}+{q}*z
abbrev cc (z : ℕ) : ℕ := 82+288*hc z

private abbrev fa : TriplingLowerAffineForm := ⟨{Bs},{Bt}⟩
private abbrev fc : TriplingLowerAffineForm := ⟨{cs},{ct}⟩

private theorem eB (z : ℕ) : BB z = fa.value z := by
  simp only [BB, hh, fa, TriplingLowerAffineForm.value]; ring
private theorem ec (z : ℕ) : cc z = fc.value z := by
  simp only [cc, hc, fc, TriplingLowerAffineForm.value]; ring

theorem low_arm (z : ℕ) : shortcutStep^[{l1}] (BB z) = shortcutStep^[{r1}] (cc z) := by
  rw [eB, ec]; exact joinEq (i:={l1}) (j:={r1}) (by decide +kernel) z

theorem high_arm (z : ℕ) : shortcutStep^[{l2}] (9*BB z-1) = shortcutStep^[{r2}] (9*cc z-1) := by
  rw [eB, ec, ← upper_value (a:=fa) (by decide) z, ← upper_value (a:=fc) (by decide) z]
  exact joinEq (i:={l2}) (j:={r2}) (by decide +kernel) z

theorem helper_live (z : ℕ) : Live (cc z) := by
  refine live_parent (guard_mod ({disj} ?_))
  show ({p}+{q}*z) % 131072 = {res}
  exact (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_lt (z : ℕ) : cc z < 2^{F} * BB z := by
  rw [ec, eB]
  simp only [fa, fc, TriplingLowerAffineForm.value]
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact lt_aff (by norm_num) (by norm_num)

theorem parent_pos (z : ℕ) : 0 < BB z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)
theorem helper_pos (z : ℕ) : 0 < cc z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)

/-- The anchor cylinder is paid (helper clause) at every weight that orders c below B. -/
theorem paid_of_order {{W : ℕ → ℕ}} (z : ℕ) (order : W (cc z) < W (BB z)) :
    Row314CommonRank.Paid W (hh z) :=
  Or.inr (Or.inr (Or.inl ⟨cc z, helper_pos z, row9 _, order,
    ⟨{l1},{r1},low_arm z⟩, ⟨{l2},{r2},high_arm z⟩⟩))

theorem order {{L mult z : ℕ}} {{price : ℕ → ℕ}} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^{F} ≤ price (BB z)) (pos : 0 < price (BB z)) :
    ThreeRow314Price.weight L price mult (cc z) < ThreeRow314Price.weight L price mult (BB z) :=
  order_gen (helper_live z) (row288 _) (live_parent guard) (row288 _) (helper_lt z)
    (parent_pos z) scale pos

/-- Rank-generic: `Paid` at every row-314 price weight with price c · 2^{F} ≤ price B. -/
theorem paid {{L mult z : ℕ}} {{price : ℕ → ℕ}} (guard : Row314CommonRank.Guard (hh z))
    (scale : price (cc z) * 2^{F} ≤ price (BB z)) (pos : 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid_of_order z (order guard scale pos)

/-- Fee shape: price 1 at the helper, price 2^{F} at the caller. -/
theorem paid_of_fees {{L mult z : ℕ}} {{price : ℕ → ℕ}} (guard : Row314CommonRank.Guard (hh z))
    (low : price (cc z) = 1) (high : price (BB z) = 2^{F}) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid guard (by rw [low, high, Nat.one_mul]) (by rw [high]; positivity)

/-- Membership form: every guarded h ≡ {h0} mod 2^{k}. -/
theorem paid_class {{L mult h : ℕ}} {{price : ℕ → ℕ}} (guard : Row314CommonRank.Guard h)
    (cls : h % {N} = {a})
    (scale : ∀ z, price (cc z) * 2^{F} ≤ price (BB z)) (pos : ∀ z, 0 < price (BB z)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) h := by
  rw [class_eq cls] at guard ⊢
  exact paid guard (scale _) (pos _)

end M{key}
''')
out.append('\n'+''.join(f'#print axioms M{k}.{t}\n' for k in sel for t in ['low_arm','high_arm','helper_live','helper_lt','paid','paid_of_fees','paid_class']))
out.append('end CollatzConjecture.Row314IntegerAnchors\n')
open(sys.argv[2],'w').write(''.join(out))
