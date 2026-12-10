import Collatz.Community.Ledger.TriplingFixedHeightSparse
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! The genuine sparse incidence of the growing lower-arm residual witnesses.
The lower forward and inverse-bank exclusions are separate statements.
Credit: @JulianJuan's lower-arm strategy; the growing-precision construction
and canonical request witness are from @polarisli, findings n-3399945cf9.
-/
namespace CollatzConjecture.LowerArmSparseMembership
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyPaperRequestBounds
open private odd_then_reserve reserve_growth from
  Collatz.Community.Ledger.TriplingFixedHeightSparse

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def ray : RequestRay := ⟨4358143,2985984,34865146,23887872⟩

private def chunk : Nat × Nat × String :=
  (64,5556351,"yevO3Yfd293o_qPQr7tQ_VfgW3box-6s7_DQL3W_l3rLkq1_N80866HMkmXX_gh0866HcbMNvu-BDp511PYWaed9DGSzrrfwlSaed9DGSzrrfwQaed9DWINvu-BDp511PYINvu-BHv0866HsRaed9DubV1Vv2DWoqretH8Ha_Tfv0N6Kts2zfIpqfr3X38SppOK1F8FaqjSdB_6tpOK1F8bo08")

private theorem chunk_mem : chunk ∈ chunks :=
  List.mem_of_getElem? (show chunks[270]?=some chunk by decide +kernel)

private theorem ray_in_chunk : ray ∈ decodeChunk chunk :=
  List.mem_of_getElem? (show (decodeChunk chunk)[29]?=some ray by decide +kernel)

theorem ray_mem : ray ∈ paperRequests := by
  change ray ∈ initialRequests ++ chunks.flatMap decodeChunk
  apply List.mem_append.mpr
  exact Or.inr (List.mem_flatMap.mpr ⟨chunk,chunk_mem,ray_in_chunk⟩)

theorem source_survives (q H v : Nat) (hH : 4*q≤H)
    (hv : 0<v) (cap : v<3^q) :
    let n := 2^(H+1)*v-1
    drops n (Nat.size n) n=false := by
  let n := 2^(H+1)*v-1
  change drops n n.size n=false
  have prodpos : 0<2^(H+1)*v := by positivity
  have nplus : n+1=2^(H+1)*v := by dsimp [n]; omega
  have powers : 3^q≤2^(2*q) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3≤2^2) q
  have vcap : v<2^(2*q) := cap.trans_le powers
  have size : n.size≤2*q+(H+1) := by
    apply Nat.size_le.mpr
    have small := Nat.mul_lt_mul_of_pos_left vcap (by positivity : 0<(2:Nat)^(H+1))
    rw [←pow_add,show (H+1)+2*q=2*q+(H+1) by omega] at small
    dsimp [n]
    omega
  have growth : 2^((H+1)+2*q)≤3^(H+1) :=
    reserve_growth (2*q) (H+1) (by omega)
  have weight : 2^(2*q)*(n+1)≤3^(H+1)*v := by
    calc
      _ = 2^((H+1)+2*q)*v := by rw [nplus,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right v growth
  have reserve : 2^(2*q)*n≤3^(H+1)*v-1 := by
    rw [Nat.mul_add,Nat.mul_one] at weight
    have positive : 0<(2:Nat)^(2*q) := by positivity
    omega
  have full := odd_then_reserve n (H+1) (2*q) v hv le_rfl reserve
  cases test : drops n n.size n with
  | false => rfl
  | true =>
    have bad := drops_mono n _ _ n size test
    rw [full] at bad
    contradiction

theorem request_coordinates (q H v : Nat) (hq : 6≤q) (hH : 4*q≤H)
    (hv : 0<v) (ternary : (2^(H+4)*v-6)%729=721) :
    ∃ t, parent ray t=2^(H+4)*v-6 ∧
      source ray t=2^(H+1)*v-1 := by
  let B := 2^(H+4)*v-6
  have powlo : (2:Nat)^28≤2^(H+4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at powlo
  have prodlo : 2^(H+4)≤2^(H+4)*v :=
    Nat.le_mul_of_pos_right _ hv
  have large : 34865146≤B := by dsimp [B]; omega
  have div2 : 32768 ∣ 2^(H+4)*v := by
    change 2^15 ∣ 2^(H+4)*v
    exact (Nat.pow_dvd_pow 2 (by omega : 15≤H+4)).trans (dvd_mul_right _ _)
  have binary : B%32768=32762 := by
    obtain ⟨w,hw⟩ := div2
    dsimp [B] at large ⊢
    omega
  have d2 : 32768 ∣ B-34865146 := Nat.dvd_of_mod_eq_zero (by omega)
  have d3 : 729 ∣ B-34865146 := Nat.dvd_of_mod_eq_zero (by
    change B%729=721 at ternary
    omega)
  have both : 23887872 ∣ B-34865146 := by
    exact (show Nat.Coprime 32768 729 by decide).mul_dvd_of_dvd_of_dvd d2 d3
  obtain ⟨t,ht⟩ := both
  have par : parent ray t=B := by
    change 34865146+23887872*t=B
    omega
  have factor : 2^(H+4)*v=8*(2^(H+1)*v) := by
    rw [show H+4=(H+1)+3 by omega,pow_add]
    norm_num
    ring
  have relation : 8*source ray t+2=parent ray t := by
    change 8*(4358143+2985984*t)+2=34865146+23887872*t
    omega
  rw [par] at relation
  have src : source ray t=2^(H+1)*v-1 := by
    dsimp [B] at relation
    rw [factor] at relation
    omega
  exact ⟨t,par,src⟩

theorem sparse_member (q H v : Nat) (hq : 6≤q) (hH : 4*q≤H)
    (hv : 0<v) (cap : v<3^q) (ternary : (2^(H+4)*v-6)%729=721) :
    S (2^(H+4)*v-6) := by
  obtain ⟨t,par,src⟩ := request_coordinates q H v hq hH hv ternary
  rw [←par]
  apply sparse_of_request ray_mem (by decide : 0<ray.parentStride)
  · change (34865146+23887872*t)%144=10
    omega
  · rw [src]
    exact source_survives q H v hH hv cap

#print axioms ray_mem
#print axioms source_survives
#print axioms request_coordinates
#print axioms sparse_member
end CollatzConjecture.LowerArmSparseMembership
