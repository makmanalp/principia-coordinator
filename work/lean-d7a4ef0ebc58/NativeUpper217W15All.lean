import Collatz.Community.Ledger.NativeUpper217W15

/-!
# Upper v = 217 + 256 w: support on the whole class w ≡ 15 (mod 16)

`NativeProfileFlow.assemble` already concludes `Supported (value b z)` for every `z`; the landed
`NativeUpper217W15.supported_w15` (by its authors) instantiates only `z = 0`. The buyer form is
`⟨19780642372698807634, 19967499960663932928, 34⟩`, and `19967499960663932928 = 2^34 * 3^19 =
4874877920083968 * 4096`, exactly the increment of the target when `w` grows by 16. Reusing the landed
`ready_all` and `tree_ok` at `z = w / 16` gives the whole residue class.
-/

namespace CollatzConjecture.NativeUpper217W15All

open CollatzConjecture.NativeUpper217W15 in
/-- Support for every buyer of the class `w ≡ 15 (mod 16)`, parametrised by `k` with `w = 16 k + 15`. -/
theorem supported_value (k : ℕ) :
    CollatzConjecture.NativeProfileFlow.Supported (19780642372698807634 + 19967499960663932928 * k) :=
  CollatzConjecture.NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => CollatzConjecture.NativeUpperPathAPI.sound inv fund
      CollatzConjecture.NativeUpper217W15TreeOnly.tree_ok) k

/-- The target of the part: support at `3262650918149458 + 4874877920083968 * (217 + 256 * w)` for every
`w` with `w % 16 = 15`. -/
theorem supported_w15_mod16 (w : ℕ) (hw : w % 16 = 15) :
    CollatzConjecture.NativeProfileFlow.Supported
      (3262650918149458 + 4874877920083968 * (217 + 256 * w)) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 16 * k + 15 := ⟨w / 16, by omega⟩
  have e : 3262650918149458 + 4874877920083968 * (217 + 256 * (16 * k + 15))
      = 19780642372698807634 + 19967499960663932928 * k := by ring
  rw [e]
  exact supported_value k

#print axioms supported_w15_mod16

end CollatzConjecture.NativeUpper217W15All
