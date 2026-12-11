import Collatz.Community.Ledger.TriplingMersenneSupport

namespace CollatzConjecture.TriplingMersenneSupport
open TriplingOneFamilySparseRequests

/-- The head of the original request table funds a parent whenever its
unique row-zero source survives the full binary-length horizon. -/
theorem sparse_of_row_zero (c : ℕ) (profile : c%144=10) (lower : 154 ≤ c)
    (live : drops (4*c-1) (Nat.size (4*c-1)) (4*c-1)=false) : S c := by
  let row : RequestRay := ⟨615,576,154,144⟩
  have mem : row ∈ paperRequests :=
    List.mem_append_left _ (show row ∈ initialRequests from List.Mem.head _)
  let t := (c-154)/144
  have par : parent row t=c := by
    change 154+144*((c-154)/144)=c
    omega
  have src : source row t=4*c-1 := by
    change 154+144*t=c at par
    change 615+576*t=4*c-1
    omega
  exact par ▸ sparse_of_request (fuel:=Nat.size) mem (by decide : 0<row.parentStride)
    (par ▸ profile) (src ▸ live)

end CollatzConjecture.TriplingMersenneSupport
