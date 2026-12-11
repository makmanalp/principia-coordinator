import Collatz.Community.Ledger.RebookedCrossedCuts
namespace CollatzConjecture.TwoHelperLedgerCuts
open RebookedCrossedCuts (separated excludes)
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
def base : Fin 10 → ℕ := ![9380236703402699919154, 47980069502283154, 14661691388404083380530, 188369053062706, 19051242651603663922, 70515083054841380146, 47244780944860978, 6078848522062580031538, 48394850239069613362, 11917123432325809714]
def step : Fin 10 → ℕ := ![32310866109186950823936, 115422332637413376, 40893439919439734636544, 949978046398464, 504857282956046106624, 112190507323565801472, 51298814505517056, 7180192468708211294208, 56095253661782900736, 28047626830891450368]

def source (i : Fin 10) (t : ℕ) := base i + step i*t

theorem different {a s b m : ℕ} (h : separated a s b m) (t u : ℕ) :
    a+s*t ≠ b+m*u := by
  intro eq
  apply excludes h t
  rw [eq]
  simp [Nat.add_mod]

private theorem familyCuts : ∀ i j : Fin 10, i ≠ j → separated (base i) (step i) (base j) (step j) := by decide +kernel

theorem pairwise (i j : Fin 10) (h : i ≠ j) (t u : ℕ) : source i t ≠ source j u :=
  different (familyCuts i j h) t u

private theorem directCuts : ∀ (i : Fin 10) (j : Fin 37),
    separated (base i) (step i) (Original54HeightOneBook.cell j).b (Original54HeightOneBook.cell j).bs := by decide +kernel

theorem no_direct (i : Fin 10) (j : Fin 37) (t u : ℕ) : source i t ≠ Original54HeightOneBook.B j u :=
  different (directCuts i j) t u

private theorem crossedCuts : ∀ (i : Fin 10) (j : Fin 36),
    separated (base i) (step i) (Original54Crossed.cell j).b (Original54Crossed.cell j).bs := by decide +kernel

theorem no_crossed (i : Fin 10) (j : Fin 36) (t u : ℕ) : source i t ≠ Original54Crossed.B j u :=
  different (crossedCuts i j) t u

#print axioms pairwise
#print axioms no_direct
#print axioms no_crossed
end CollatzConjecture.TwoHelperLedgerCuts
