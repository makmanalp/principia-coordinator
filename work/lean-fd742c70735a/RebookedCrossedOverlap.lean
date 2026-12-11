import Collatz.Community.Ledger.RebookedCrossedMerged
namespace CollatzConjecture.RebookedCrossedOverlap
open Function Original54Crossed
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def Contact (x y : ℕ) := ∃ i j : ℕ, shortcutStep^[i] x=shortcutStep^[j] y
def Sync (x y : ℕ) := ∃ i : ℕ, shortcutStep^[i] x=shortcutStep^[i] y

theorem symm {x y : ℕ} : Contact x y → Contact y x := by
  rintro ⟨i,j,eq⟩
  exact ⟨j,i,eq.symm⟩

theorem trans {x y z : ℕ} : Contact x y → Contact y z → Contact x z := by
  rintro ⟨i,j,a⟩ ⟨k,l,b⟩
  refine ⟨k+i,j+l,?_⟩
  rw [iterate_add_apply,iterate_add_apply,a,← b,← iterate_add_apply,← iterate_add_apply,Nat.add_comm k j]

theorem refl (x : ℕ) : Contact x x := ⟨0,0,rfl⟩

theorem invariant (x n : ℕ) : Contact x n ↔ Contact x (shortcutStep n) := by
  have edge : Contact n (shortcutStep n) := ⟨1,0,rfl⟩
  exact ⟨fun a => trans a edge,fun a => trans a (symm edge)⟩

theorem ordinary_iff {b d : ℕ} (cross₁ : Contact (9*b-1) d)
    (cross₂ : Contact b (9*d-1)) :
    (Contact b d ∧ Contact (9*b-1) (9*d-1)) ↔ Contact b (9*b-1) := by
  exact ⟨fun o => trans o.1 (symm cross₁),
    fun m => ⟨trans m cross₁,trans (symm m) cross₂⟩⟩

theorem both_reach {x y : ℕ} (a : ReachesOne x) (b : ReachesOne y) : Contact x y := by
  obtain ⟨i,p⟩ := (reachesOne_iff_shortcut _).mp a
  obtain ⟨j,q⟩ := (reachesOne_iff_shortcut _).mp b
  exact ⟨i,j,p.trans q.symm⟩

private theorem shift (x y n : ℕ) : Sync (shortcutStep^[n] x) (shortcutStep^[n] y) ↔ Sync x y := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+n,by simpa only [iterate_add_apply] using h⟩
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    simpa only [← iterate_add_apply,Nat.add_comm n k] using congrArg (shortcutStep^[n]) h

theorem synchrony (v : Fin 36) (q : ℕ) :
    Sync (B v q) (9*B v q-1) ↔ Sync (D v q) (9*D v q-1) := by
  let r:=cell v
  have lag : r.j+r.k=r.l+r.i := (by decide +kernel : ∀ v : Fin 36,
    (cell v).j+(cell v).k=(cell v).l+(cell v).i) v
  obtain ⟨a,b⟩:=contacts v q
  change shortcutStep^[r.i] (9*B v q-1)=shortcutStep^[r.j] (D v q) at a
  change shortcutStep^[r.k] (B v q)=shortcutStep^[r.l] (9*D v q-1) at b
  have hi : shortcutStep^[r.i+r.k] (9*B v q-1)=shortcutStep^[r.j+r.k] (D v q) := by
    simpa only [← iterate_add_apply,Nat.add_comm r.k r.i,Nat.add_comm r.k r.j] using congrArg (shortcutStep^[r.k]) a
  have lo : shortcutStep^[r.i+r.k] (B v q)=shortcutStep^[r.j+r.k] (9*D v q-1) := by
    rw [lag,Nat.add_comm r.l r.i]
    simpa only [iterate_add_apply] using congrArg (shortcutStep^[r.i]) b
  rw [← shift (B v q) (9*B v q-1) (r.i+r.k),← shift (D v q) (9*D v q-1) (r.j+r.k),hi,lo]
  exact ⟨fun ⟨n,e⟩=>⟨n,e.symm⟩,fun ⟨n,e⟩=>⟨n,e.symm⟩⟩

#print axioms ordinary_iff
#print axioms both_reach
#print axioms synchrony
end CollatzConjecture.RebookedCrossedOverlap
