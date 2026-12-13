import Collatz.Community.Ledger.TriplingGatesKernel
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! Equality of the numerical replay and the actual canonical checker.
No imported canonical proof, object or hypothesis is replaced. -/
namespace CollatzConjecture.TriplingGatesKernelBridge
open private stepForm follow finish from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem step_eq (afford : Nat × Nat → Bool) (x : Nat × Nat) (op : Nat) :
    stepForm afford x op = TriplingGatesKernel.stepForm afford x op := by
  rcases op with _|_|_|_|_|_|op <;> rfl

private theorem pay_eq (bl : List (Nat × Nat)) (A S : Nat) :
    TriplingChargedClassRank.pay bl A S = TriplingGatesKernel.pay bl A S := by
  rfl

private theorem follow_eq (afford : Nat × Nat → Bool) (word : List Nat) (x : Nat × Nat) :
    follow afford x word = TriplingGatesKernel.follow afford x word := by
  induction word generalizing x with
  | nil => rfl
  | cons op rest ih =>
      change (stepForm afford x op).bind (fun y => follow afford y rest) =
        (TriplingGatesKernel.stepForm afford x op).bind (fun y => TriplingGatesKernel.follow afford y rest)
      rw [step_eq]
      cases h : TriplingGatesKernel.stepForm afford x op with
      | none => rfl
      | some y => exact ih y

private theorem finish_eq (A S den : Nat) (x : Option (Nat × Nat)) :
    finish A S den x = TriplingGatesKernel.finish A S den x := by
  cases x <;> rfl

private theorem plain_eq (bl : List (Nat × Nat)) (a s F den : Nat) (w : List Nat) :
    TriplingChargedClassRank.gPlain bl a s F den w = TriplingGatesKernel.gPlain bl a s F den w := by
  delta TriplingChargedClassRank.gPlain TriplingGatesKernel.gPlain
  rw [pay_eq, follow_eq, finish_eq]

private theorem fork_eq (bl : List (Nat × Nat)) (a s F den : Nat) (p l r : List Nat) :
    TriplingChargedClassRank.gFork bl a s F den p l r = TriplingGatesKernel.gFork bl a s F den p l r := by
  delta TriplingChargedClassRank.gFork TriplingGatesKernel.gFork
  simp only [pay_eq, follow_eq, finish_eq]
  cases TriplingGatesKernel.follow (TriplingGatesKernel.pay bl (F*a) (F*s)) (a,s) p <;> rfl

def toCanonical : TriplingGatesKernel.NCover → TriplingLowClockTree.NCover
  | .word w => .word w
  | .fork p l r => .fork p l r
  | .two l r => .two (toCanonical l) (toCanonical r)
  | .three l m r => .three (toCanonical l) (toCanonical m) (toCanonical r)

theorem canonical_eq (bl : List (Nat × Nat)) (F den : Nat)
    (t : TriplingGatesKernel.NCover) (a s : Nat) :
    TriplingChargedClassRank.gSafe bl F den (toCanonical t) a s =
      TriplingGatesKernel.gSafe bl F den t a s := by
  induction t generalizing a s with
  | word w => exact plain_eq bl a s F den w
  | fork p l r => exact fork_eq bl a s F den p l r
  | two l r hl hr =>
      change (TriplingChargedClassRank.gSafe bl F den (toCanonical l) a (2*s) &&
        TriplingChargedClassRank.gSafe bl F den (toCanonical r) (a+s) (2*s)) =
        (TriplingGatesKernel.gSafe bl F den l a (2*s) &&
        TriplingGatesKernel.gSafe bl F den r (a+s) (2*s))
      rw [hl, hr]
  | three l m r hl hm hr =>
      change (TriplingChargedClassRank.gSafe bl F den (toCanonical l) a (3*s) &&
        TriplingChargedClassRank.gSafe bl F den (toCanonical m) (a+s) (3*s) &&
        TriplingChargedClassRank.gSafe bl F den (toCanonical r) (a+2*s) (3*s)) =
        (TriplingGatesKernel.gSafe bl F den l a (3*s) &&
        TriplingGatesKernel.gSafe bl F den m (a+s) (3*s) &&
        TriplingGatesKernel.gSafe bl F den r (a+2*s) (3*s))
      rw [hl, hm, hr]

theorem canonical_accepts {bl : List (Nat × Nat)} {F den a s : Nat}
    {t : TriplingGatesKernel.NCover}
    (h : TriplingGatesKernel.gSafe bl F den t a s = true) :
    TriplingChargedClassRank.gSafe bl F den (toCanonical t) a s = true :=
  (canonical_eq bl F den t a s).trans h

#print axioms canonical_eq
#print axioms canonical_accepts
end CollatzConjecture.TriplingGatesKernelBridge
