import Collatz.Community.Ledger.TwoHelperBook
import Collatz.Community.Ledger.TwoHelperRankReplay
namespace CollatzConjecture.TwoHelperCatalog
open TwoHelperPath (Path)
set_option maxHeartbeats 6500000
set_option maxRecDepth 15000
def cell : Fin 10 → Fin 46 := ![3, 7, 17, 22, 28, 33, 34, 39, 40, 44]
def start : Fin 10 → ℕ := ![121333697182, 2542075554, 24275136305895, 77969, 7885712158, 29187683866, 1222225, 2516163936117, 40063303575, 19730997470]
def stride : Fin 10 → ℕ := ![417942208512, 6115295232, 67706637778944, 393216, 208971104256, 46438023168, 1327104, 2972033482752, 46438023168, 46438023168]
def baseB : Fin 10 → ℕ := ![9380236703402699919154, 47980069502283154, 14661691388404083380530, 188369053062706, 19051242651603663922, 70515083054841380146, 47244780944860978, 6078848522062580031538, 48394850239069613362, 11917123432325809714]
def stepB : Fin 10 → ℕ := ![32310866109186950823936, 115422332637413376, 40893439919439734636544, 949978046398464, 504857282956046106624, 112190507323565801472, 51298814505517056, 7180192468708211294208, 56095253661782900736, 28047626830891450368]
def B (i : Fin 10) (t : ℕ) := baseB i + stepB i*t
def baseD : Fin 10 → ℕ := ![7336584688547267218, 632549744414866, 978549776197501536658, 2651930860114, 847677971986027282, 42356823113050625170, 591226592596498, 405714163749721146514, 1614983176770709906, 1193057965690454674]
def stepD : Fin 10 → ℕ := ![25271367137715290112, 1521681143169024, 2729307650873251332096, 13374150672384, 22463437455746924544, 67390312367240773632, 641959232274432, 479219999055934390272, 1871953121312243712, 2807929681968365568]
def D (i : Fin 10) (t : ℕ) := baseD i + stepD i*t
def baseE : Fin 10 → ℕ := ![58692677508378137746, 355809231233362, 7828398209580012293266, 100576933361362, 6781423775888218258, 5294602889131328146, 21284157333473938, 1026963976991481652114, 12919865414165679250, 9544463725523637394]
def stepE : Fin 10 → ℕ := ![202170937101722320896, 855945643032576, 21834461206986010656768, 507227047723008, 179707499645975396352, 8423789045905096704, 23110532361879552, 1213025622610333925376, 14975624970497949696, 22463437455746924544]
def E (i : Fin 10) (t : ℕ) := baseE i + stepE i*t
def minimumFee : Fin 10 → ℕ := ![6718464, 14155777, 573308928, 573308929, 382205952, 644972545, 483729409, 181398529, 286654464, 859963392]
private theorem alignB (i : Fin 10) (t : ℕ) :
    TwoHelperBook.B (cell i) (start i+stride i*t)=B i t := by
  have ⟨a,b⟩ := (by decide +kernel : ∀ j : Fin 10,
    (TwoHelperBook.row (cell j)).b+(TwoHelperBook.row (cell j)).bs*start j = baseB j ∧
    (TwoHelperBook.row (cell j)).bs*stride j = stepB j) i
  unfold TwoHelperBook.B B
  rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,a,b]
private theorem alignD (i : Fin 10) (t : ℕ) :
    TwoHelperBook.D (cell i) (start i+stride i*t)=D i t := by
  have ⟨a,b⟩ := (by decide +kernel : ∀ j : Fin 10,
    (TwoHelperBook.row (cell j)).d+(TwoHelperBook.row (cell j)).ds*start j = baseD j ∧
    (TwoHelperBook.row (cell j)).ds*stride j = stepD j) i
  unfold TwoHelperBook.D D
  rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,a,b]
private theorem alignE (i : Fin 10) (t : ℕ) :
    TwoHelperBook.E (cell i) (start i+stride i*t)=E i t := by
  have ⟨a,b⟩ := (by decide +kernel : ∀ j : Fin 10,
    (TwoHelperBook.row (cell j)).e+(TwoHelperBook.row (cell j)).es*start j = baseE j ∧
    (TwoHelperBook.row (cell j)).es*stride j = stepE j) i
  unfold TwoHelperBook.E E
  rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,a,b]

theorem contacts (i : Fin 10) (t : ℕ) : Path (B i t) (D i t) (E i t)
    (TwoHelperBook.row (cell i)).da (TwoHelperBook.row (cell i)).ea := by
  rw [←alignB,←alignD,←alignE]
  exact TwoHelperBook.contacts _ _

theorem minimum (i : Fin 10) (p : ℕ) :
    (∀ t : ℕ, max (2^30*D i t) (2^30*E i t)<p*B i t) ↔ minimumFee i≤p := by
  unfold B D E
  rw [TwoHelperPath.constant_fees]
  fin_cases i <;> simp [baseB, stepB, baseD, stepD, baseE, stepE, minimumFee] <;> omega

private theorem donors (i : Fin 10) (t : ℕ) :
    0<D i t ∧ D i t%9=1 ∧ 0<E i t ∧ E i t%9=1 := by
  have ⟨a,b,c,d,e,f⟩ := (by decide +kernel : ∀ j : Fin 10,
    0<baseD j ∧ baseD j%9=1 ∧ stepD j%9=0 ∧ 0<baseE j ∧ baseE j%9=1 ∧ stepE j%9=0) i
  unfold D E
  refine ⟨by omega,?_,by omega,?_⟩ <;> simp [Nat.add_mod,Nat.mul_mod,b,c,e,f]

def Covered (W : ℕ→ℕ) (n : ℕ) : Prop :=
  ∃ i t, n=B i t ∧ minimumFee i*B i t≤W n ∧ W (D i t)≤2^30*D i t ∧ W (E i t)≤2^30*E i t

theorem pays {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ}
    {n : ℕ} (on : Covered W n) (below : TriplingAgreementBelowWith W P n) : TwoHelperRankReplay.Q P n := by
  obtain ⟨i,t,rfl,p,d,e⟩:=on
  obtain ⟨posD,rowD,posE,rowE⟩:=donors i t
  exact TwoHelperPath.buy inv (contacts i t) posD rowD posE rowE
    ((max_le_max d e).trans_lt ((((minimum i _).mpr le_rfl) t).trans_le p)) below

theorem residual {P G : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {W V : ℕ→ℕ}
    (grows : ∀ n,W n≤V n) (same : ∀ n, ¬Covered W n → V n=W n) :
    (∀ n,G n → TriplingAgreementBelowWith W P n → TwoHelperRankReplay.Q P n) ↔
    (∀ n,G n → ¬Covered W n → TriplingAgreementBelowWith V P n → TwoHelperRankReplay.Q P n) :=
  TwoHelperRankReplay.residual_iff grows same (fun _ h => pays inv h)

#print axioms minimum
#print axioms pays
#print axioms residual
end CollatzConjecture.TwoHelperCatalog
