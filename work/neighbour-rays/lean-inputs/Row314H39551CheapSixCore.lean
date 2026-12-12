import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
namespace CollatzConjecture.Row314H39551CheapSix
open ThreeHeightSixGateCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

/-- The actual h=39551 carry buyer. -/
def B (w : ℕ) : ℕ := 213666426690994+433811768034816*w

/-- A dyadic class `w ≡ p.2 (mod 2^p.1)` on which the buyer is CheapSix. -/
def Good (p : ℕ × ℕ) : Prop :=
  ∀ w, w % 2^p.1 = p.2 → Row314TwoFamilyIndependentFootprints.CheapSix (B w)

/-- The class lies on the affine helper `f` with a natural index, in the companion-six residue. -/
def check (f : Form) (p : ℕ × ℕ) : Bool :=
  decide (f.constant ≤ 213666426690994+433811768034816*p.2 ∧
    (213666426690994+433811768034816*p.2 - f.constant) % f.slope = 0 ∧
    (433811768034816*2^p.1) % f.slope = 0 ∧
    (213666426690994+433811768034816*p.2) % 4608 = 946 ∧
    (433811768034816*2^p.1) % 4608 = 0)

theorem split {p : ℕ × ℕ} {w : ℕ} (hw : w % 2^p.1 = p.2) :
    B w = (213666426690994+433811768034816*p.2) + (433811768034816*2^p.1)*(w/2^p.1) := by
  have d := Nat.mod_add_div w (2^p.1)
  rw [hw] at d
  generalize w/2^p.1 = z at d ⊢
  subst d
  unfold B
  ring

theorem value_of {c d b0 D z : ℕ} (hc : c ≤ b0) (h1 : (b0 - c) % d = 0) (h2 : D % d = 0) :
    ∃ t, b0 + D*z = c + d*t := by
  obtain ⟨x, hx⟩ := Nat.dvd_of_mod_eq_zero h1
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero h2
  subst hy
  refine ⟨x + y*z, ?_⟩
  have e : d*(x+y*z) = d*x + d*y*z := by ring
  rw [e]
  generalize d*x = X at hx ⊢
  generalize d*y*z = Y
  omega

theorem residue {b0 D z : ℕ} (h3 : b0 % 4608 = 946) (h4 : D % 4608 = 0) :
    (b0 + D*z) % 4608 = 946 := by
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero h4
  rw [hy, mul_assoc, Nat.add_mul_mod_self_left]
  exact h3

/-- A ticket of an actual height-one `Used` list certifies a whole class. -/
theorem ticket {rs : List Row314FootOne.Ticket} (u : Row314TwoFamilyIndependentOne.Used rs)
    (i : ℕ) (hi : i < rs.length := by decide +kernel) {p : ℕ × ℕ}
    (h : check rs[i].gate.form p = true := by decide +kernel) : Good p := by
  intro w hw
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hc, h1, h2, h3, h4⟩ := h
  obtain ⟨t, ht⟩ := value_of (z := w/2^p.1) hc h1 h2
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨?_, rs, u, rs[i], List.getElem_mem hi, t, ?_⟩
  · rw [split hw]; exact residue h3 h4
  · rw [split hw]; exact ht

/-- A companion-six image ray certifies a whole class. -/
theorem image {C S : ℕ}
    (mk : ∀ t, (C+S*t)%4608=946 → Row314TwoFamilyLower.SixImages (C+S*t))
    {p : ℕ × ℕ} (h : check ⟨C,S⟩ p = true := by decide +kernel) : Good p := by
  intro w hw
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hc, h1, h2, h3, h4⟩ := h
  obtain ⟨t, ht⟩ := value_of (z := w/2^p.1) hc h1 h2
  have e : B w = C + S*t := (split hw).trans ht
  have six : (C+S*t)%4608=946 := by rw [← e, split hw]; exact residue h3 h4
  refine Or.inr (Or.inr ?_)
  rw [e]
  exact mk t six

theorem cons {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : Good a) (t : ∀ x ∈ l, Good x) :
    ∀ x ∈ a :: l, Good x := List.forall_mem_cons.2 ⟨h, t⟩

theorem nil : ∀ x ∈ ([] : List (ℕ × ℕ)), Good x := fun _ h => by simp at h

#print axioms ticket
#print axioms image

def s0 : List (ℕ × ℕ) := [(14,5169),(16,12661),(18,76854),(18,206480),(7,39),(8,50),(10,15),(10,273),(10,420),(11,543),(11,967),(11,1138),(11,1350),(11,1603),(11,1853),(12,355),(12,1285),(12,1399),(12,1955),(12,2328),(12,2803),(13,1187),(13,1579),(13,1807),(13,2082),(13,3439),(13,4973),(13,5299),(13,5593),(13,5990),(13,6632),(13,6833),(13,6916),(13,7159),(13,8188),(14,47),(14,1415),(14,2003),(14,3243),(14,4027),(14,4483),(14,4796),(14,5983),(14,6066),(14,7193),(14,8889),(14,9575),(14,10359),(14,11388),(14,13525),(14,14079),(14,14878),(14,15564),(15,353),(15,488),(15,963),(15,2699),(15,4189),(15,5237),(15,7144),(15,7340),(15,7611),(15,8041),(15,9835),(15,10315),(15,10461),(15,10521),(15,13672),(15,14373),(15,14735),(15,15956),(15,17471),(15,19484),(15,20004),(15,20019),(15,20637),(15,21587),(15,22499),(15,23396),(15,24768),(15,26336),(15,26969),(15,27919),(15,28145),(15,30414),(15,32668),(16,699),(16,1596),(16,1905),(16,1935),(16,5659),(16,8267),(16,9217),(16,9722),(16,10144),(16,10167),(16,11433),(16,11818),(16,11908),(16,12383)]

theorem s0_sound : ∀ p ∈ s0, Good p := by
  unfold s0
  exact
    cons (image Row314TwoFamilyLower.SixImages.ray1 (p := (14,5169))) <|
    cons (image Row314TwoFamilyLower.SixImages.ray6 (p := (16,12661))) <|
    cons (image Row314TwoFamilyLower.SixImages.ray4 (p := (18,76854))) <|
    cons (image Row314TwoFamilyLower.SixImages.ray8 (p := (18,206480))) <|
    cons (ticket .breplace243_170 7 (p := (7,39))) <|
    cons (ticket .breplace2187_2158 4 (p := (8,50))) <|
    cons (ticket .breplace243_71 0 (p := (10,15))) <|
    cons (ticket .breplace243_129 0 (p := (10,273))) <|
    cons (ticket .btickets81_24 0 (p := (10,420))) <|
    cons (ticket .breplace729_193 0 (p := (11,543))) <|
    cons (ticket .breplace2187_622 0 (p := (11,967))) <|
    cons (ticket .btickets243_229 0 (p := (11,1138))) <|
    cons (ticket .breplace729_515 0 (p := (11,1350))) <|
    cons (ticket .breplace243_236 0 (p := (11,1603))) <|
    cons (ticket .breplace729_307 4 (p := (11,1853))) <|
    cons (ticket .breplace2187_397 0 (p := (12,355))) <|
    cons (ticket .btickets243_161 0 (p := (12,1285))) <|
    cons (ticket .breplace729_547 31 (p := (12,1399))) <|
    cons (ticket .breplace243_25 16 (p := (12,1955))) <|
    cons (ticket .breplace729_21 5 (p := (12,2328))) <|
    cons (ticket .btickets81_37 0 (p := (12,2803))) <|
    cons (ticket .btickets729_681 0 (p := (13,1187))) <|
    cons (ticket .breplace243_127 0 (p := (13,1579))) <|
    cons (ticket .breplace729_445 12 (p := (13,1807))) <|
    cons (ticket .breplace243_71 5 (p := (13,2082))) <|
    cons (ticket .breplace243_134 0 (p := (13,3439))) <|
    cons (ticket .breplace729_70 0 (p := (13,4973))) <|
    cons (ticket .breplace729_627 0 (p := (13,5299))) <|
    cons (ticket .breplace729_563 0 (p := (13,5593))) <|
    cons (ticket .breplace2187_1437 0 (p := (13,5990))) <|
    cons (ticket .breplace2187_76 0 (p := (13,6632))) <|
    cons (ticket .breplace729_91 0 (p := (13,6833))) <|
    cons (ticket .breplace243_125 6 (p := (13,6916))) <|
    cons (ticket .breplace243_148 0 (p := (13,7159))) <|
    cons (ticket .btickets243_68 0 (p := (13,8188))) <|
    cons (ticket .breplace81_20 0 (p := (14,47))) <|
    cons (ticket .breplace243_124 0 (p := (14,1415))) <|
    cons (ticket .breplace729_512 0 (p := (14,2003))) <|
    cons (ticket .breplace729_276 0 (p := (14,3243))) <|
    cons (ticket .breplace729_721 5 (p := (14,4027))) <|
    cons (ticket .breplace729_40 0 (p := (14,4483))) <|
    cons (ticket .breplace729_252 3 (p := (14,4796))) <|
    cons (ticket .breplace729_115 0 (p := (14,5983))) <|
    cons (ticket .breplace729_493 0 (p := (14,6066))) <|
    cons (ticket .breplace729_51 0 (p := (14,7193))) <|
    cons (ticket .breplace729_710 0 (p := (14,8889))) <|
    cons (ticket .breplace729_630 0 (p := (14,9575))) <|
    cons (ticket .breplace243_110 0 (p := (14,10359))) <|
    cons (ticket .breplace729_70 6 (p := (14,11388))) <|
    cons (ticket .breplace729_169 12 (p := (14,13525))) <|
    cons (ticket .breplace243_117 0 (p := (14,14079))) <|
    cons (ticket .breplace729_375 0 (p := (14,14878))) <|
    cons (ticket .btickets729_295 0 (p := (14,15564))) <|
    cons (ticket .breplace243_147 14 (p := (15,353))) <|
    cons (ticket .breplace243_117 5 (p := (15,488))) <|
    cons (ticket .btickets729_524 3 (p := (15,963))) <|
    cons (ticket .breplace2187_2065 0 (p := (15,2699))) <|
    cons (ticket .breplace729_714 0 (p := (15,4189))) <|
    cons (ticket .breplace243_71 25 (p := (15,5237))) <|
    cons (ticket .btickets729_496 0 (p := (15,7144))) <|
    cons (ticket .breplace729_335 12 (p := (15,7340))) <|
    cons (ticket .breplace2187_1392 4 (p := (15,7611))) <|
    cons (ticket .breplace729_398 0 (p := (15,8041))) <|
    cons (ticket .breplace729_202 0 (p := (15,9835))) <|
    cons (ticket .breplace2187_822 0 (p := (15,10315))) <|
    cons (ticket .breplace729_189 10 (p := (15,10461))) <|
    cons (ticket .breplace729_162 0 (p := (15,10521))) <|
    cons (ticket .breplace243_151 0 (p := (15,13672))) <|
    cons (ticket .btickets729_575 0 (p := (15,14373))) <|
    cons (ticket .breplace729_465 15 (p := (15,14735))) <|
    cons (ticket .btickets729_437 0 (p := (15,15956))) <|
    cons (ticket .breplace729_1 0 (p := (15,17471))) <|
    cons (ticket .breplace729_662 14 (p := (15,19484))) <|
    cons (ticket .breplace243_210 0 (p := (15,20004))) <|
    cons (ticket .btickets729_63 0 (p := (15,20019))) <|
    cons (ticket .breplace243_152 3 (p := (15,20637))) <|
    cons (ticket .breplace243_164 0 (p := (15,21587))) <|
    cons (ticket .breplace729_556 0 (p := (15,22499))) <|
    cons (ticket .breplace729_458 0 (p := (15,23396))) <|
    cons (ticket .btickets729_378 0 (p := (15,24768))) <|
    cons (ticket .breplace729_512 5 (p := (15,26336))) <|
    cons (ticket .breplace243_211 0 (p := (15,26969))) <|
    cons (ticket .breplace729_709 0 (p := (15,27919))) <|
    cons (ticket .breplace729_44 0 (p := (15,28145))) <|
    cons (ticket .breplace2187_2053 12 (p := (15,30414))) <|
    cons (ticket .breplace729_571 17 (p := (15,32668))) <|
    cons (ticket .breplace729_498 7 (p := (16,699))) <|
    cons (ticket .btickets729_449 0 (p := (16,1596))) <|
    cons (ticket .breplace2187_2 2 (p := (16,1905))) <|
    cons (ticket .breplace243_54 0 (p := (16,1935))) <|
    cons (ticket .breplace729_262 14 (p := (16,5659))) <|
    cons (ticket .breplace729_448 8 (p := (16,8267))) <|
    cons (ticket .breplace243_211 13 (p := (16,9217))) <|
    cons (ticket .breplace729_75 9 (p := (16,9722))) <|
    cons (ticket .breplace729_17 0 (p := (16,10144))) <|
    cons (ticket .breplace243_217 13 (p := (16,10167))) <|
    cons (ticket .breplace729_645 0 (p := (16,11433))) <|
    cons (ticket .breplace243_0 16 (p := (16,11818))) <|
    cons (ticket .breplace729_162 5 (p := (16,11908))) <|
    cons (ticket .breplace729_408 0 (p := (16,12383))) <|
    nil

#print axioms s0_sound
end CollatzConjecture.Row314H39551CheapSix
