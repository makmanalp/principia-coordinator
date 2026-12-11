import Collatz.Community.Ledger.Original54Crossed
namespace CollatzConjecture.RebookedCrossedMerged
open Function
open Original54Crossed (cell B)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

structure Window where
  bits : ℕ
  offset : ℕ
  clock : ℕ

def window : Fin 36 → Window := ![⟨0,0,16⟩,
⟨0,0,28⟩,
⟨0,0,31⟩,
⟨4,5,41⟩,
⟨6,25,37⟩,
⟨4,5,42⟩,
⟨0,0,38⟩,
⟨7,84,37⟩,
⟨6,39,49⟩,
⟨6,45,28⟩,
⟨0,0,18⟩,
⟨8,3,44⟩,
⟨0,0,19⟩,
⟨5,5,51⟩,
⟨0,0,38⟩,
⟨10,679,32⟩,
⟨6,21,41⟩,
⟨0,0,30⟩,
⟨6,39,40⟩,
⟨4,5,46⟩,
⟨13,631,57⟩,
⟨10,736,42⟩,
⟨4,4,37⟩,
⟨10,163,43⟩,
⟨15,2453,54⟩,
⟨4,8,51⟩,
⟨16,1956,55⟩,
⟨6,5,46⟩,
⟨8,120,51⟩,
⟨0,0,18⟩,
⟨6,24,37⟩,
⟨0,0,40⟩,
⟨6,63,50⟩,
⟨12,2198,57⟩,
⟨12,1510,54⟩,
⟨10,977,56⟩]

def base (v : Fin 36) := B v (window v).offset
def stride (v : Fin 36) := (cell v).bs*2^(window v).bits
private theorem book : ∀ v : Fin 36, let c:=(window v).clock
    0<base v ∧ pair c c (base v) (9*base v-1) (stride v) (9*stride v) := by
  decide +kernel

theorem merged_on {a s n : ℕ} (pos : 0<a)
    (cert : pair n n a (9*a-1) s (9*s)) (t : ℕ) :
    shortcutStep^[n] (a+s*t)=shortcutStep^[n] (9*(a+s*t)-1) := by
  have eq : 9*(a+s*t)-1=9*a-1+(9*s)*t := by rw [Nat.mul_add,←Nat.mul_assoc];omega
  rw [eq]
  exact lift cert t

theorem all_cells (v : Fin 36) (t : ℕ) :
    let w:=window v
    let b:=B v (w.offset+2^w.bits*t)
    shortcutStep^[w.clock] b=shortcutStep^[w.clock] (9*b-1) := by
  have eq : B v ((window v).offset+2^(window v).bits*t)=base v+stride v*t := by
    unfold base stride B
    ring
  change shortcutStep^[_] (B v _)=shortcutStep^[_] (9*B v _-1)
  rw [eq]
  exact merged_on (book v).1 (book v).2 t

theorem shield_whole (t : ℕ) :
    let b:=15696664490396818+18260173718028288*t
    shortcutStep^[18] b=shortcutStep^[18] (9*b-1) :=
  merged_on (by decide) (by decide +kernel) t

theorem keep_window (t : ℕ) :
    let b:=24189760472563404082+56095253661782900736*(912+4096*t)
    shortcutStep^[57] b=shortcutStep^[57] (9*b-1) := by
  let a : ℕ:=24189760472563404082+56095253661782900736*912
  let s : ℕ:=56095253661782900736*4096
  have eq : 24189760472563404082+56095253661782900736*(912+4096*t)=a+s*t := by dsimp [a,s];ring
  change shortcutStep^[57] (_+_*(912+4096*t))=shortcutStep^[57] (9*(_+_*(912+4096*t))-1)
  rw [eq]
  exact merged_on (by decide) (by decide +kernel) t

#print axioms all_cells
#print axioms shield_whole
#print axioms keep_window
end CollatzConjecture.RebookedCrossedMerged
