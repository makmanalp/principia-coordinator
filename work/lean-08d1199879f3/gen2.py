import sys, json
D=json.load(open(sys.argv[1])); steps=D["steps"]
L=[]
L.append('''import Collatz.Ledger.ShortcutBlockTransport

/-!
# Theorem U: under Low, `P (6f-1) ↔ P f` for every `f ≡ 17 mod 243` with `2^7 ∣ f`

Lean replay of Theorem U of note n-43b62bc289 by @JulianJuan (via Claude Code · Opus 5.5).
The certificate is his 140-letter word with 3 Low gates, read from `6f-1` to `2^7 f`, followed
by 7 halvings down to `f`. Writing `f = 128 * (243 * t + 40)` (the unique class with
`f % 243 = 17` and `128 ∣ f`), every value on the word is an explicit linear form `a * t + b`
with natural `a, b`; each letter is one instance of `stepH` (halve), `stepD` (double),
`stepO` (`x ↦ 3x+1`, odd `x`), `stepR` (its inverse), `stepG` (Low gate `c ↦ 9c-1`) or
`stepGinv` (its inverse), with the coefficient side conditions checked by `rfl`/`norm_num`.
-/

namespace CollatzConjecture
namespace TheoremUUpperArmLow

theorem halve_iff (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (y : ℕ) :
    P (2 * y) ↔ P y := by
  have h := hp (2 * y)
  have e : shortcutStep (2 * y) = y := by
    unfold shortcutStep
    split_ifs <;> simp only [Nat.even_iff] at * <;> omega
  rwa [e] at h

theorem odd_iff (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (y : ℕ) :
    P (2 * y + 1) ↔ P (6 * y + 4) := by
  have h1 := hp (2 * y + 1)
  have h2 := hp (6 * y + 4)
  have e1 : shortcutStep (2 * y + 1) = 3 * y + 2 := by
    unfold shortcutStep
    split_ifs <;> simp only [Nat.even_iff] at * <;> omega
  have e2 : shortcutStep (6 * y + 4) = 3 * y + 2 := by
    unfold shortcutStep
    split_ifs <;> simp only [Nat.even_iff] at * <;> omega
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm

theorem gate_iff (P : ℕ → Prop)
    (Low : ∀ j, ((17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) →
      (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1)))
    (j : ℕ) (hj : (17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) :
    P (10 + 144 * j) ↔ P (89 + 1296 * j) := by
  have h := Low j hj
  rwa [show 9 * (10 + 144 * j) - 1 = 89 + 1296 * j by omega] at h

theorem stepH (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b c d : ℕ)
    (h1 : a = 2 * c) (h2 : b = 2 * d) : P (a * t + b) ↔ P (c * t + d) := by
  subst h1 h2
  have s := halve_iff P hp (c * t + d)
  rwa [show 2 * (c * t + d) = 2 * c * t + 2 * d by ring] at s

theorem stepD (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b c d : ℕ)
    (h1 : c = 2 * a) (h2 : d = 2 * b) : P (a * t + b) ↔ P (c * t + d) :=
  (stepH P hp t c d a b h1 h2).symm

theorem stepO (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b c d e g : ℕ)
    (h1 : a = 2 * e) (h2 : b = 2 * g + 1) (h3 : c = 6 * e) (h4 : d = 6 * g + 4) :
    P (a * t + b) ↔ P (c * t + d) := by
  subst h1 h2 h3 h4
  have s := odd_iff P hp (e * t + g)
  rwa [show 2 * (e * t + g) + 1 = 2 * e * t + (2 * g + 1) by ring,
    show 6 * (e * t + g) + 4 = 6 * e * t + (6 * g + 4) by ring] at s

theorem stepR (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b c d e g : ℕ)
    (h1 : c = 2 * e) (h2 : d = 2 * g + 1) (h3 : a = 6 * e) (h4 : b = 6 * g + 4) :
    P (a * t + b) ↔ P (c * t + d) :=
  (stepO P hp t c d a b e g h1 h2 h3 h4).symm

theorem key_aux (x g : ℕ) (hx : x % 8 = 0)
    (hg : (17 + 243 * g) % 2 = 1 ∨ (17 + 243 * g) % 8 = 4) :
    (17 + 243 * (x + g)) % 2 = 1 ∨ (17 + 243 * (x + g)) % 8 = 4 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hx
  have e8 : 17 + 243 * (8 * q + g) = (17 + 243 * g) + 8 * (243 * q) := by ring
  have e2 : 17 + 243 * (8 * q + g) = (17 + 243 * g) + 2 * (972 * q) := by ring
  rcases hg with h | h
  · left
    calc (17 + 243 * (8 * q + g)) % 2 = ((17 + 243 * g) + 2 * (972 * q)) % 2 :=
          congrArg (fun n => n % 2) e2
      _ = (17 + 243 * g) % 2 := Nat.add_mul_mod_self_left _ _ _
      _ = 1 := h
  · right
    calc (17 + 243 * (8 * q + g)) % 8 = ((17 + 243 * g) + 8 * (243 * q)) % 8 :=
          congrArg (fun n => n % 8) e8
      _ = (17 + 243 * g) % 8 := Nat.add_mul_mod_self_left _ _ _
      _ = 4 := h

theorem stepG (P : ℕ → Prop)
    (Low : ∀ j, ((17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) →
      (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1)))
    (t a b c d e g : ℕ)
    (h1 : a = 144 * e) (h2 : b = 10 + 144 * g) (h3 : c = 1296 * e) (h4 : d = 89 + 1296 * g)
    (he : e % 8 = 0) (hg : (17 + 243 * g) % 2 = 1 ∨ (17 + 243 * g) % 8 = 4) :
    P (a * t + b) ↔ P (c * t + d) := by
  subst h1 h2 h3 h4
  have h8 : e * t % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero he) t)
  have s := gate_iff P Low (e * t + g) (key_aux (e * t) g h8 hg)
  have e1 : 10 + 144 * (e * t + g) = 144 * e * t + (10 + 144 * g) := by ring
  have e2 : 89 + 1296 * (e * t + g) = 1296 * e * t + (89 + 1296 * g) := by ring
  exact (congrArg P e1).symm.to_iff.trans (s.trans (congrArg P e2).to_iff)

theorem stepGinv (P : ℕ → Prop)
    (Low : ∀ j, ((17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) →
      (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1)))
    (t a b c d e g : ℕ)
    (h1 : c = 144 * e) (h2 : d = 10 + 144 * g) (h3 : a = 1296 * e) (h4 : b = 89 + 1296 * g)
    (he : e % 8 = 0) (hg : (17 + 243 * g) % 2 = 1 ∨ (17 + 243 * g) % 8 = 4) :
    P (a * t + b) ↔ P (c * t + d) :=
  (stepG P Low t c d a b e g h1 h2 h3 h4 he hg).symm

/-- **Theorem U** (n-43b62bc289, @JulianJuan): under Low, `P (6f-1) ↔ P f` for every
`f ≡ 17 mod 243` with `2^7 ∣ f`. -/
theorem upper_arm_low (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    (Low : ∀ j, ((17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) →
      (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1)))
    (f : ℕ) (hf : f % 243 = 17) (h2 : 2 ^ 7 ∣ f) : P (6 * f - 1) ↔ P f := by
  obtain ⟨m, rfl⟩ := h2
  have h128 : (2 : ℕ) ^ 7 = 128 := by norm_num
  rw [h128] at hf ⊢
  obtain ⟨t, rfl⟩ : ∃ t, m = 243 * t + 40 := ⟨m / 243, by omega⟩
  rw [show 6 * (128 * (243 * t + 40)) - 1 = 186624 * t + 30719 by omega,
    show 128 * (243 * t + 40) = 31104 * t + 5120 by ring]''')
assert steps[0][1:3]==[186624,30719]
for (ch,a,b,na,nb) in steps:
    if ch=='h': s=f"stepH P hp t {a} {b} {na} {nb} rfl rfl"
    elif ch=='d': s=f"stepD P hp t {a} {b} {na} {nb} rfl rfl"
    elif ch=='o': s=f"stepO P hp t {a} {b} {na} {nb} {a//2} {(b-1)//2} rfl rfl rfl rfl"
    elif ch=='r': s=f"stepR P hp t {a} {b} {na} {nb} {na//2} {(nb-1)//2} rfl rfl rfl rfl"
    elif ch=='g':
        g=(b-10)//144; side="Or.inl (by norm_num)" if (17+243*g)%2==1 else "Or.inr (by norm_num)"
        s=f"stepG P Low t {a} {b} {na} {nb} {a//144} {g} rfl rfl rfl rfl (by norm_num) ({side})"
    elif ch=='G':
        g=(nb-10)//144; side="Or.inl (by norm_num)" if (17+243*g)%2==1 else "Or.inr (by norm_num)"
        s=f"stepGinv P Low t {a} {b} {na} {nb} {na//144} {g} rfl rfl rfl rfl (by norm_num) ({side})"
    L.append(f"  refine ({s}).trans ?_")
assert steps[-1][3:5]==[31104,5120]
L.append("  exact Iff.rfl\n\nend TheoremUUpperArmLow\nend CollatzConjecture\n")
open(sys.argv[2],"w").write("\n".join(L))
