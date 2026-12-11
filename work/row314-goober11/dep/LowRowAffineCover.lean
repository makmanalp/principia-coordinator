import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.LowRowAffineCover

open ThreeHeightSixGateCertificates
open ThreeCompanionSevenRank (Cheap7)
open private endpoints_labels mod_val avoids_at from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-- Low row 314 or low row 224 outside the listed (modulus, residue) exclusions.
The paired `Cheap7` hypothesis in `Buy` supplies the original low-row guards. -/
def Low (deny : List (ℕ × ℕ)) (c : ℕ) : Prop :=
  (c % 288 = 244 ∧ ∀ mr ∈ deny, c % mr.1 ≠ mr.2) ∨ c % 288 = 82

abbrev Buy (cap : ℕ) (deny : List (ℕ × ℕ)) (P : ℕ → Prop) (caller : ℕ) : Prop :=
  ∀ c, Cheap7 c → Low deny c → 0 < c → c % 9 = 1 → c ≤ cap*caller →
    (P c ↔ P (9*c-1))

private def ValidGate (cap : ℕ) (deny : List (ℕ × ℕ)) (source : Form) (g : Gate) : Prop :=
  g.Valid source ∧ g.form.slope % 288 = 0 ∧
    ((g.form.constant % 288 = 244 ∧
      (deny.all fun mr => decide (Avoids g.form.constant g.form.slope mr.1 mr.2)) = true)
      ∨ g.form.constant % 288 = 82) ∧
    g.form.constant ≤ cap*source.constant ∧ g.form.slope ≤ cap*source.slope

private instance (cap : ℕ) (deny : List (ℕ × ℕ)) (source : Form) (g : Gate) :
    Decidable (ValidGate cap deny source g) := by
  unfold ValidGate
  infer_instance

private theorem gate_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cap : ℕ} {deny : List (ℕ × ℕ)} {source : Form} {g : Gate}
    (ok : ValidGate cap deny source g) (u : ℕ)
    (buy : Buy cap deny P (value source u)) : P (value g.entry u) ↔ P (value g.exit u) := by
  obtain ⟨⟨pos, precise, safe, _, _⟩, fixed, row, base, slope⟩ := ok
  obtain ⟨cheap, _, unit⟩ := safe_at safe u
  have low : Low deny (value g.form u) := by
    rcases row with ⟨row, excluded⟩ | row
    · refine Or.inl ⟨mod_val g.form u _ _ row fixed, ?_⟩
      intro mr mem
      exact avoids_at (of_decide_eq_true (List.all_eq_true.mp excluded mr mem)) u
    · exact Or.inr (mod_val g.form u _ _ row fixed)
  have capValue : value g.form u ≤ cap*value source u := calc
    _ ≤ cap*source.constant+(cap*source.slope)*u :=
      Nat.add_le_add base (Nat.mul_le_mul_right u slope)
    _ = _ := by unfold value; ring
  have paid := buy _ cheap low (by unfold value; omega) unit capValue
  obtain ⟨lower, upper⟩ := endpoints_labels inv (k := u) pos precise
  have forward := lower.symm.trans (paid.trans upper)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using forward
  · simpa [Gate.entry, Gate.exit, h] using forward.symm

private theorem path_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cap : ℕ} {deny : List (ℕ × ℕ)} {source : Form} {gs : List Gate} {a b : Form}
    (safe : gs.all (fun g => decide (ValidGate cap deny source g)) = true)
    (path : connects a gs b = true) (u : ℕ) (buy : Buy cap deny P (value source u)) :
    P (value a u) ↔ P (value b u) := by
  induction gs generalizing a with
  | nil =>
    rw [show a = b from of_decide_eq_true path]
  | cons g gs ih =>
    have ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp safe
    have ⟨edge, rest⟩ := Bool.and_eq_true_iff.mp path
    rw [show a = g.entry from of_decide_eq_true edge]
    exact (gate_sound inv (of_decide_eq_true ok) u buy).trans (ih tail rest)

structure Leaf where
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

def Leaf.source (base stride : ℕ) (l : Leaf) : Form :=
  ⟨base+stride*l.seed, stride*l.period⟩

def Leaf.Valid (base stride cap : ℕ) (deny : List (ℕ × ℕ)) (l : Leaf) : Prop :=
  let f := l.source base stride
  0 < f.constant ∧ 2^l.clocks ∣ f.slope ∧
  l.gates.all (fun g => decide (ValidGate cap deny f g)) = true ∧
  connects (endpoint f l.clocks) l.gates (endpoint (upper f) l.clocks) = true

instance (base stride cap : ℕ) (deny : List (ℕ × ℕ)) (l : Leaf) :
    Decidable (l.Valid base stride cap deny) := by
  unfold Leaf.Valid
  infer_instance

theorem Leaf.pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {base stride cap : ℕ} {deny : List (ℕ × ℕ)} {l : Leaf}
    (ok : l.Valid base stride cap deny) (u : ℕ) (buy : Buy cap deny P (value (l.source base stride) u)) :
    P (value (l.source base stride) u) ↔ P (9*value (l.source base stride) u-1) := by
  obtain ⟨pos, precise, safe, path⟩ := ok
  obtain ⟨lower, upper⟩ := endpoints_labels inv (k := u) pos precise
  exact lower.trans ((path_sound inv safe path u buy).trans upper.symm)

#print axioms Leaf.pay
end CollatzConjecture.LowRowAffineCover
