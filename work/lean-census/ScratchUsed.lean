import Collatz.Community.Ledger.Row314CompFiveGraph

namespace CollatzConjecture.Row314B16SelectedTerminal

open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 30000

/-- Node 4244 of the CompFive book has a primitive (bare) edge whose gate form, at
parameter 90, is the B16 buyer `34893586 + 37748736*776`. -/
theorem book_4244_hit :
    ((Row314CompFiveGraph.book.get 4244).map fun n => n.edges.any fun e =>
      e.prior.isNone && value e.gate.form 90 == 34893586 + 37748736*776) = some true := by
  decide +kernel

theorem used_4244 : Row314CompFiveGraph.Used 4244 90 (34893586 + 37748736*776) := by
  have hb := book_4244_hit
  cases hn : Row314CompFiveGraph.book.get 4244 with
  | none => rw [hn] at hb; exact absurd hb (by simp)
  | some n =>
    rw [hn] at hb
    have hb' : (n.edges.any fun e =>
        e.prior.isNone && value e.gate.form 90 == 34893586 + 37748736*776) = true :=
      Option.some.inj hb
    obtain ⟨e, mem, he⟩ := List.any_eq_true.mp hb'
    obtain ⟨bare, val⟩ := Bool.and_eq_true_iff.mp he
    have bare' : e.prior = none := Option.isNone_iff_eq_none.mp bare
    have val' : value e.gate.form 90 = 34893586 + 37748736*776 := beq_iff_eq.mp val
    rw [← val']
    exact Row314AffineTerminals.Terminal.primitive hn mem bare'

end CollatzConjecture.Row314B16SelectedTerminal
