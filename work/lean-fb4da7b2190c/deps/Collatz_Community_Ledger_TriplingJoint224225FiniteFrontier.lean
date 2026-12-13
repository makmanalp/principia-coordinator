import Collatz.Community.Ledger.TriplingJoint224225PartialCompletion

namespace CollatzConjecture.TriplingJoint224225FiniteFrontier
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank TriplingJoint224225PartialCompletion

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- Old block certificates can be imported one at a time at their exact coordinates. -/
def closedBlocks : PartialCover → ℕ → ℕ → List (Coord × NCover)
  | .hole, _, _ => []
  | .known u, a, s => [((a,s),u)]
  | .two l r, a, s => closedBlocks l a (2*s) ++ closedBlocks r (a+s) (2*s)
  | .three l m r, a, s => (closedBlocks l a (3*s) ++ closedBlocks m (a+s) (3*s)) ++ closedBlocks r (a+2*s) (3*s)

theorem known_eq_block_checks (marks : List Coord) (F den : ℕ) (t : PartialCover) (a s : ℕ) :
    checkedKnown marks F den t a s = (closedBlocks t a s).all (fun e => gSafe marks F den e.2 e.1.1 e.1.2) := by
  unfold checkedKnown
  induction t generalizing a s with
  | hole => rfl
  | known u => simp [test,closedBlocks]
  | two l r il ir => simp only [test,closedBlocks,List.all_append,il,ir]
  | three l m r il im ir => simp only [test,closedBlocks,List.all_append,il,im,ir]

/-- Install an entire previously certified tree at the physical coordinate of each known slot. -/
def install (bank : Coord → NCover) : PartialCover → ℕ → ℕ → PartialCover
  | .hole, _, _ => .hole
  | .known _, a, s => .known (bank (a,s))
  | .two l r, a, s => .two (install bank l a (2*s)) (install bank r (a+s) (2*s))
  | .three l m r, a, s => .three (install bank l a (3*s)) (install bank m (a+s) (3*s))
      (install bank r (a+2*s) (3*s))

theorem missing_install (bank : Coord → NCover) (t : PartialCover) (a s : ℕ) :
    missing (install bank t a s) a s = missing t a s := by
  induction t generalizing a s with
  | hole => rfl
  | known u => rfl
  | two l r il ir => simp only [install,missing,il,ir]
  | three l m r il im ir => simp only [install,missing,il,im,ir]

def knownSlots : PartialCover → ℕ
  | .hole => 0
  | .known _ => 1
  | .two l r => knownSlots l + knownSlots r
  | .three l m r => knownSlots l + knownSlots m + knownSlots r

theorem installed_block_count (bank : Coord → NCover) (t : PartialCover) (a s : ℕ) :
    (closedBlocks (install bank t a s) a s).length = knownSlots t := by
  induction t generalizing a s with
  | hole => rfl
  | known u => rfl
  | two l r il ir => simp only [install,closedBlocks,knownSlots,List.length_append,il,ir]
  | three l m r il im ir => simp only [install,closedBlocks,knownSlots,List.length_append,il,im,ir]

/-- The endpoint-106 packet has SHA-256 86542c0af1cb28a8d7076f394fd540f43b53e3d323cb436e978c31ab65ac0442.
The word in each known slot is replaced by its archived whole tree through `install`. -/
def frozenShape : PartialCover :=
  (.two (.known (.word [])) (.two (.two (.two (.known (.word [])) (.three (.known (.word [])) (.three (.two (.three (.known (.word [])) (.three (.three (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) .hole (.known (.word [])))) (.known (.word [])))))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.two (.two (.known (.word [])) (.two (.three (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.three (.two .hole (.two .hole (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.known (.word [])))))) (.known (.word [])) (.known (.word []))) (.two (.two (.known (.word [])) (.three (.three (.known (.word [])) (.two (.two (.known (.word [])) .hole) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word [])))) (.two (.three (.known (.word [])) (.three (.three (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) (.two .hole (.known (.word [])))) (.three (.three (.known (.word [])) (.two .hole (.known (.word []))) (.known (.word []))) (.known (.word [])) (.three (.known (.word [])) (.two (.two (.known (.word [])) (.three (.three (.known (.word [])) (.two (.two (.known (.word [])) .hole) (.known (.word []))) (.two (.known (.word [])) (.two (.known (.word [])) .hole))) (.known (.word [])) (.known (.word [])))) (.known (.word []))) (.known (.word [])))) (.known (.word [])))))) (.known (.word []))))) (.known (.word [])))) (.known (.word [])))) (.known (.word []))) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.three (.three (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.two .hole (.known (.word [])))) (.known (.word []))))) (.known (.word []))))) (.known (.word []))))) (.three (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.three (.two (.two (.two (.known (.word [])) (.two (.known (.word [])) (.three (.three (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.three (.three (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))))) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word []))))) (.known (.word [])))) (.three (.two (.known (.word [])) (.two (.known (.word [])) (.three (.known (.word [])) (.two (.three (.three (.three (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.two (.three (.three (.known (.word [])) (.known (.word [])) .hole) (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) .hole (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word []))))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.two (.known (.word [])) (.two (.two (.three (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.known (.word [])) (.three (.three (.three (.three (.three (.known (.word [])) (.two (.known (.word [])) .hole) (.known (.word []))) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.two (.known (.word [])) .hole) (.known (.word []))))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word [])))) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.two (.known (.word [])) (.two (.three (.three .hole (.known (.word [])) (.known (.word []))) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) .hole)) (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word []))))))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))))) (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.two (.two (.two (.known (.word [])) (.two (.two (.two (.three (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.two (.two (.known (.word [])) (.two .hole (.known (.word [])))) .hole) (.known (.word [])))) (.known (.word [])))) (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word []))) (.known (.word [])))))))) (.known (.word [])) (.known (.word []))))) (.two (.three (.three (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.three (.known (.word [])) (.two (.three (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) .hole)) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.two (.known (.word [])) (.three (.known (.word [])) (.two (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.three (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.three (.known (.word [])) (.two (.two (.two (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word []))))) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))))) (.known (.word [])) (.known (.word [])))))) (.known (.word []))) (.known (.word []))) (.known (.word []))))))) (.known (.word []))) (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) (.three (.three (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) .hole (.known (.word []))))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word [])))) (.known (.word [])) (.known (.word [])))))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.three (.two (.three (.two (.known (.word [])) (.three (.known (.word [])) (.two (.two (.known (.word [])) (.two (.three (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word []))))) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word [])))) (.known (.word [])) (.two (.known (.word [])) (.two (.two (.three (.three (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) (.three (.two (.two (.two (.known (.word [])) (.two (.two (.two (.two (.two (.known (.word [])) (.two (.two (.three (.known (.word [])) .hole (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.two (.known (.word [])) (.two (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) .hole (.known (.word [])))) (.known (.word []))) (.known (.word [])))))) (.two (.three (.two (.known (.word [])) (.three (.three (.two (.three (.three .hole (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word []))))) (.two (.three (.known (.word [])) (.two (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.three (.three (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.two (.three (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.two (.three (.three (.known (.word [])) (.known (.word [])) .hole) (.three (.known (.word [])) (.known (.word [])) .hole) (.two (.two .hole (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])))))))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])))))) (.three (.two (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.three (.three (.three (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.three (.known (.word [])) (.three .hole (.two (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) .hole))) .hole) (.known (.word []))) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two .hole (.known (.word []))))) (.known (.word [])))) (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.two (.two (.known (.word [])) (.three (.two (.known (.word [])) (.three (.known (.word [])) (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.known (.word [])) .hole)) (.known (.word [])))) (.two (.two (.known (.word [])) (.two (.two .hole (.known (.word []))) (.known (.word [])))) (.known (.word []))))) (.three (.three .hole (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word [])))))) (.known (.word [])) (.known (.word [])))) (.known (.word []))) (.known (.word [])))) (.three (.known (.word [])) (.two (.known (.word [])) (.two (.two (.known (.word [])) (.three (.three (.known (.word [])) (.two (.two (.two (.two (.two (.three (.known (.word [])) (.three (.three .hole (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) .hole (.known (.word []))) (.known (.word []))))) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.three .hole (.three (.known (.word [])) .hole (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])))))) (.three (.known (.word [])) (.three (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) (.three (.two (.known (.word [])) (.two (.two (.two .hole (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.known (.word [])) (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.three (.known (.word [])) (.three (.known (.word [])) (.three (.three (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.three .hole (.known (.word [])) .hole) .hole (.known (.word [])))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two (.three (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word []))) (.three (.known (.word [])) (.known (.word [])) .hole)) (.known (.word []))))) (.two (.two (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) .hole) (.three .hole (.known (.word [])) (.known (.word []))) (.known (.word [])))) (.known (.word []))))) (.known (.word [])))) (.known (.word [])))) (.three (.two (.three (.three (.known (.word [])) (.known (.word [])) (.three (.three (.known (.word [])) (.three (.known (.word [])) (.three (.two (.three .hole (.known (.word [])) (.known (.word []))) (.two (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word []))))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) (.two (.two (.three (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) .hole (.known (.word [])))))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.known (.word []))))))))) (.two (.two (.known (.word [])) (.two (.three (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.three (.two (.three (.two (.known (.word [])) (.three (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) (.two (.three (.known (.word [])) (.two (.known (.word [])) (.three (.known (.word [])) (.two (.known (.word [])) (.three (.known (.word [])) (.two (.two (.known (.word [])) .hole) (.known (.word []))) (.known (.word [])))) (.known (.word [])))) .hole) (.three .hole (.known (.word [])) (.known (.word []))))) (.known (.word []))) (.known (.word [])))) (.two (.three (.known (.word [])) (.two (.known (.word [])) (.three (.known (.word [])) (.two (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) .hole (.known (.word [])))) (.known (.word []))) (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word [])))))) (.known (.word [])))) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.two (.known (.word [])) (.three (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.three (.known (.word [])) (.two (.three (.known (.word [])) .hole (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word []))))) (.known (.word [])) (.known (.word [])))) (.known (.word []))))) (.three (.two (.known (.word [])) (.three (.known (.word [])) (.two (.known (.word [])) (.three (.two (.three (.known (.word [])) (.known (.word [])) .hole) (.three .hole (.known (.word [])) (.known (.word [])))) (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) .hole) (.known (.word []))))) (.two (.three (.two (.three (.known (.word [])) (.known (.word [])) .hole) (.three .hole (.known (.word [])) (.known (.word [])))) (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) .hole) (.three .hole (.known (.word [])) (.known (.word []))))) (.known (.word []))))) (.known (.word [])) (.known (.word []))))) (.three (.known (.word [])) (.two (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.two (.two .hole (.known (.word []))) (.known (.word []))) (.two .hole (.known (.word [])))))) (.two (.three (.two .hole (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])))) (.known (.word [])))) (.known (.word [])))) (.two (.known (.word [])) (.two (.three (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) .hole)) (.known (.word []))))) (.known (.word []))) (.known (.word [])) (.known (.word [])))))))) (.known (.word [])) (.known (.word []))) (.three (.two (.known (.word [])) (.three (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.two (.known (.word [])) (.three (.known (.word [])) (.three .hole (.known (.word [])) .hole) (.known (.word [])))) (.known (.word [])) (.known (.word []))))) (.known (.word [])) (.known (.word [])))) (.two (.three (.two (.two (.three (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.three (.three (.two (.known (.word [])) (.two (.known (.word [])) .hole)) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))))) (.three (.two (.two (.two (.known (.word [])) (.two (.known (.word [])) .hole)) (.known (.word []))) (.known (.word []))) (.three (.three (.known (.word [])) (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) .hole))) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two .hole (.known (.word [])))) (.known (.word []))))) (.known (.word [])))) (.three (.two (.two (.known (.word [])) (.two (.two .hole (.two (.known (.word [])) (.two .hole (.two (.two .hole (.two .hole .hole)) (.known (.word [])))))) .hole)) (.known (.word []))) (.known (.word [])) (.two (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.three (.known (.word [])) .hole (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])))) (.known (.word []))) (.known (.word []))))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.two (.three (.known (.word [])) (.known (.word [])) (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.three (.three (.known (.word [])) (.known (.word [])) (.two (.two .hole (.known (.word []))) (.known (.word [])))) (.known (.word [])) .hole) (.known (.word []))))) (.known (.word [])) (.known (.word []))))) (.three (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.three .hole .hole (.known (.word []))) (.known (.word [])))) (.two (.two (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.two (.three (.known (.word [])) .hole .hole) (.known (.word []))) (.two (.two (.two (.two (.known (.word [])) (.three .hole .hole (.known (.word [])))) (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.known (.word []))))) (.known (.word [])))) (.known (.word []))) (.known (.word []))))) (.known (.word [])))))) (.known (.word [])) (.known (.word []))))) (.three (.two (.three (.three (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two .hole (.two .hole (.known (.word [])))))) (.known (.word []))) (.known (.word []))))))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))))) (.three (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.three (.three (.known (.word [])) (.known (.word [])) .hole) .hole (.known (.word []))) (.three (.known (.word [])) (.three .hole (.known (.word [])) (.known (.word []))) .hole))))) (.two (.two (.known (.word [])) (.three (.known (.word [])) (.three (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.two (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two .hole (.known (.word []))))) (.known (.word [])))) (.three (.two (.known (.word [])) (.two (.known (.word [])) .hole)) (.known (.word [])) (.known (.word [])))) (.known (.word []))) (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.three .hole (.known (.word [])) (.known (.word []))) .hole (.known (.word []))))))) (.known (.word []))))))) (.known (.word [])) (.known (.word []))) (.known (.word [])))) (.two (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) .hole))) (.known (.word [])))) (.known (.word [])))) (.known (.word []))))))))))) (.three (.two (.two (.known (.word [])) (.two (.known (.word [])) (.two (.three (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) (.two (.three .hole (.known (.word [])) (.known (.word []))) (.three (.known (.word [])) .hole (.known (.word []))))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.known (.word []))))) (.known (.word []))) (.known (.word [])) (.three (.known (.word [])) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.two (.three (.three (.three (.known (.word [])) (.three (.known (.word [])) (.three (.three (.known (.word [])) (.two (.known (.word [])) (.three (.three (.known (.word [])) (.known (.word [])) (.two (.known (.word [])) (.two (.two (.known (.word [])) .hole) (.known (.word []))))) (.known (.word [])) (.known (.word [])))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.two (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.two (.known (.word [])) (.two (.two (.two (.known (.word [])) (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) (.three (.three (.three (.three (.known (.word [])) .hole (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word []))))) (.known (.word []))) (.known (.word [])))) (.known (.word [])))) (.two (.known (.word [])) (.two (.known (.word [])) (.two (.two (.three (.known (.word [])) (.three (.three (.three (.known (.word [])) (.known (.word [])) (.three (.known (.word [])) .hole (.known (.word [])))) (.known (.word [])) (.known (.word []))) (.known (.word [])) (.known (.word []))) (.known (.word []))) (.known (.word []))) (.known (.word []))))))) (.known (.word [])))))) (.known (.word []))))) (.known (.word []))))) (.known (.word []))))

def frozen106 (bank : Coord → NCover) : PartialCover := install bank frozenShape 2 1

def frontier106 : List Coord :=
  [(3561723,5668704), (693531,8957952), (5172507,17915904), (1799451,2985984), (866331,6718464),
   (10404891,26873856), (16376859,80621568), (3492062235,5804752896), (5426979867,5804752896), (1067259,8957952),
   (237819,663552), (128523291,1088391168), (13935643,20155392), (31851547,60466176), (430900315,644972544),
   (1577518171,1934917632), (27792475,644972544), (1819382875,1934917632), (1485122587,4586471424), (911813659,1146617856),
   (841831,995328), (2897464039,10319560704), (4770919,7558272), (1303791,4478976), (647343855,1719926784),
   (4140783,6718464), (44271,13436928), (48605611647,69657034752), (56345282175,69657034752), (17646929535,92876046336),
   (48049599,362797056), (2708561343,2902376448), (289914303,362797056), (1311120831,2902376448), (80840127,95551488),
   (17139135,95551488), (550335,8957952), (336031,8957952), (4815007,8957952), (615967,3359232),
   (5094943,10077696), (3128479,40310784), (18089503,204073344), (154138399,204073344), (40764319,68024448),
   (19209247,120932352), (113267743,120932352), (45243295,60466176), (11650975,60466176), (2365855,90699264),
   (47715487,181398528), (211285663,322486272), (180834625663,278628139008), (1532258431,1934917632), (564799615,1934917632),
   (6632319103,11609505792), (3729942655,11609505792), (799697023,1934917632), (38146687,53747712), (11272831,53747712),
   (44118655,53747712), (37151359,53747712), (10277503,53747712), (43123327,53747712), (16249471,53747712),
   (439423,3981312), (937087,1990656), (66175,995328), (257778367,286654464), (4912063,26873856),
   (22827967,26873856), (110822335,143327232), (36504511,47775744), (386859967,429981696), (52429759,143327232),
   (2165695,15925248), (26053567,63700992), (57904063,254803968), (185306047,509607936), (440110015,509607936),
   (6147007,7962624), (128240575,322486272), (692550079,3869835264), (262568383,322486272), (130687423,1146617856),
   (512893375,1146617856), (53973950911,146767085568), (102896312767,146767085568), (212971626943,1174136684544), (604350521791,1174136684544),
   (2788959679,6879707136), (6228813247,13759414272), (14542783,20155392), (3345343,6718464), (4465087,20155392),
   (6704575,6718464), (625853887,1528823808), (458638783,573308928), (1694836159,15479341056), (3414762943,5159780352),
   (156183487,161243136), (3652255,30233088), (18768799,30233088), (3125583487,4353564672), (1319586751,3869835264),
   (180807103,322486272)]

private theorem frozen_frontier : missing frozenShape 2 1 = frontier106 := by decide +kernel

theorem exact_frontier (bank : Coord → NCover) : missing (frozen106 bank) 2 1 = frontier106 :=
  (missing_install bank frozenShape 2 1).trans frozen_frontier

theorem frontier_count : frontier106.length = 106 := by decide +kernel

theorem frontier_distinct : frontier106.Nodup := by decide +kernel

private theorem frozen_count : knownSlots frozenShape = 873 := by decide +kernel

theorem block_count (bank : Coord → NCover) : (closedBlocks (frozen106 bank) 2 1).length = 873 :=
  (installed_block_count bank frozenShape 2 1).trans frozen_count

/-- This is the separately supplied, one-time kernel proof for the 873 previous known blocks. -/
def Frozen106KnownBank (bank : Coord → NCover) : Prop :=
  checkedKnown TriplingJoint224225Seven.marks 38 38 (frozen106 bank) 2 1 = true

theorem known_bank_of_blocks (bank : Coord → NCover)
    (checked : ∀ e ∈ closedBlocks (frozen106 bank) 2 1,
      gSafe TriplingJoint224225Seven.marks 38 38 e.2 e.1.1 e.1.2 = true) : Frozen106KnownBank bank := by
  unfold Frozen106KnownBank
  rw [known_eq_block_checks]
  exact List.all_eq_true.mpr checked

theorem certified_of_106 (bank : Coord → NCover) (known : Frozen106KnownBank bank)
    (repairs : ∀ c ∈ frontier106, SevenObligation c) : TriplingJoint224225Seven.Certified := by
  apply certified (frozen106 bank) known
  rw [exact_frontier]
  exact repairs

/-- New partial grafts need independent checks only at places listed by `frontier106`. -/
theorem known_after_graft (bank : Coord → NCover) (known : Frozen106KnownBank bank)
    (replacement : Coord → PartialCover)
    (new : ∀ c ∈ frontier106, checkedKnown TriplingJoint224225Seven.marks 38 38 (replacement c) c.1 c.2 = true) :
    checkedKnown TriplingJoint224225Seven.marks 38 38 (graft replacement (frozen106 bank) 2 1) 2 1 = true := by
  apply graft_checked _ _ known
  rw [exact_frontier]
  exact new

theorem frontier_after_graft (bank : Coord → NCover) (replacement : Coord → PartialCover) :
    missing (graft replacement (frozen106 bank) 2 1) 2 1 =
      frontier106.flatMap (fun c => missing (replacement c) c.1 c.2) := by
  rw [missing_graft,exact_frontier]

theorem certified_after_graft (bank : Coord → NCover) (known : Frozen106KnownBank bank)
    (replacement : Coord → PartialCover)
    (new : ∀ c ∈ frontier106, checkedKnown TriplingJoint224225Seven.marks 38 38 (replacement c) c.1 c.2 = true)
    (remaining : ∀ c ∈ frontier106.flatMap (fun c => missing (replacement c) c.1 c.2), SevenObligation c) :
    TriplingJoint224225Seven.Certified := by
  apply certified _ (known_after_graft bank known replacement new)
  rw [frontier_after_graft]
  exact remaining

/-- With whole-coordinate repairs, the new obligations are the old list with accepted coordinates removed. -/
def outstanding (done : List Coord) : List Coord := frontier106.filter (fun c => !done.contains c)

theorem certified_with_completed (bank : Coord → NCover) (known : Frozen106KnownBank bank)
    (done : List Coord) (accepted : ∀ c ∈ done, SevenObligation c)
    (remaining : ∀ c ∈ outstanding done, SevenObligation c) : TriplingJoint224225Seven.Certified := by
  apply certified_of_106 bank known
  intro c hc
  by_cases h : c ∈ done
  · exact accepted c h
  · exact remaining c (by simp [outstanding,h,hc])

/-- The original group topology accepts a complete group directly at its own starting coordinate. -/
def groupTree : PartialCover := (.two .hole (.two (.two (.two .hole (.three .hole (.three (.two (.three .hole (.three .hole .hole .hole) .hole) .hole) (.three .hole .hole .hole) (.three .hole (.two .hole (.three .hole .hole .hole)) .hole)) (.three (.three .hole .hole .hole) .hole .hole))) (.two (.three (.three (.three .hole .hole .hole) .hole .hole) .hole .hole) (.three (.three (.two (.three (.three .hole .hole .hole) .hole .hole) (.three (.two .hole .hole) (.three .hole .hole .hole) (.three .hole .hole .hole))) (.three (.three .hole .hole .hole) (.two .hole (.two .hole .hole)) (.two (.three .hole (.two .hole .hole) .hole) .hole)) (.two .hole (.three .hole .hole .hole))) (.three .hole (.three (.three (.two .hole (.two .hole .hole)) .hole .hole) (.three .hole .hole (.two (.two .hole .hole) .hole)) (.three .hole (.two (.two .hole .hole) .hole) (.two .hole (.two .hole (.two .hole (.two .hole (.two .hole (.two (.two .hole .hole) .hole)))))))) (.three (.two (.three (.two (.two (.two .hole (.two .hole (.three .hole .hole .hole))) .hole) .hole) .hole .hole) .hole) .hole .hole)) .hole))) .hole))

def groupCoordinates : List Coord :=
  [(2,2), (3,16), (11,48), (27,864), (315,2592),
   (1179,2592), (2043,2592), (603,864), (171,288), (75,432),
   (219,432), (363,432), (123,432), (267,864), (699,2592),
   (1563,2592), (2427,2592), (411,432), (43,432), (187,432),
   (331,432), (91,144), (139,144), (7,432), (151,432),
   (295,432), (55,144), (103,144), (23,48), (39,48),
   (15,2592), (879,2592), (1743,2592), (303,864), (591,864),
   (159,1728), (1023,1728), (447,2592), (1311,2592), (2175,2592),
   (735,2592), (1599,2592), (2463,2592), (63,1296), (495,1296),
   (927,1296), (207,864), (639,1728), (1503,1728), (351,2592),
   (1215,5184), (3807,5184), (2079,2592), (783,864), (111,288),
   (255,864), (543,864), (831,864), (31,144), (79,2592),
   (1375,5184), (3967,5184), (511,1296), (943,1296), (223,1296),
   (655,1296), (1087,5184), (3679,5184), (2383,2592), (367,1296),
   (799,5184), (3391,5184), (2095,2592), (1231,2592), (2527,5184),
   (5119,10368), (10303,20736), (20671,41472), (41407,165888), (124351,165888),
   (82879,82944), (127,20736), (10495,41472), (31231,124416), (72703,124416),
   (114175,124416), (5311,10368), (2719,5184), (991,2592), (1855,2592),
   (559,864), (271,432), (415,432), (47,48), (5,4)]

theorem exact_groups : missing groupTree 2 1 = groupCoordinates := by decide +kernel

theorem group_count : groupCoordinates.length = 95 := by decide +kernel

theorem certified_of_original_groups (groups : ∀ c ∈ groupCoordinates, SevenObligation c) :
    TriplingJoint224225Seven.Certified := by
  apply certified groupTree (by decide +kernel)
  rw [exact_groups]
  exact groups

#print axioms known_eq_block_checks
#print axioms exact_frontier
#print axioms frontier_count
#print axioms frontier_distinct
#print axioms block_count
#print axioms known_bank_of_blocks
#print axioms certified_of_106
#print axioms known_after_graft
#print axioms frontier_after_graft
#print axioms certified_after_graft
#print axioms certified_with_completed
#print axioms exact_groups
#print axioms group_count
#print axioms certified_of_original_groups
end CollatzConjecture.TriplingJoint224225FiniteFrontier
