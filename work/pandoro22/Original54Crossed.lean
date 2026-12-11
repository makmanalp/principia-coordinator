import Collatz.Community.Ledger.Original54HeightOneBook
namespace CollatzConjecture.Original54Crossed
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
structure Cell where
  b : ℕ
  bs : ℕ
  d : ℕ
  ds : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  margin : ℕ

def cell : Fin 36 → Cell := ![⟨6047214848146,9895604649984,12612589714,20639121408,28,8,40,20,479⟩,
⟨46284273967762,79164837199872,868810047634,1486016741376,28,8,43,23,53⟩,
⟨347713998994,618475290624,19580997394,34828517376,31,11,36,16,17⟩,
⟨9636531346,1236950581248,571698514,73383542784,25,13,37,25,16⟩,
⟨3378240658,19327352832,450940690,2579890176,25,11,31,17,7⟩,
⟨1251611788114,2473901162496,237878973586,470184984576,31,8,38,15,5⟩,
⟨1729703464210,2473901162496,410466740050,587068342272,27,17,38,28,4⟩,
⟨146673336466,260919263232,43458766354,77309411328,12,15,30,33,3⟩,
⟨4634122888018,79164837199872,2229405139090,38084983750656,32,4,43,15,2⟩,
⟨25539346,37748736,21548818,31850496,21,16,22,17,1⟩,
⟨70852005010,309237645312,39854252818,173946175488,18,14,35,31,1⟩,
⟨453134933074,618475290624,362917272466,495338913792,29,16,36,23,1⟩,
⟨31281479337106,39582418599936,17595832127122,22265110462464,19,15,42,38,1⟩,
⟨325931080833586,633318697598976,1147145294674,2229025112064,35,11,46,22,284⟩,
⟨776254812793138,1266637395197952,2878264152658,4696546738176,21,5,47,31,269⟩,
⟨27154738,37748736,268498,373248,22,9,13,0,101⟩,
⟨299941636402,309237645312,4448597266,4586471424,22,8,35,21,67⟩,
⟨882205272370,927712935936,18379276498,19327352832,19,15,35,31,48⟩,
⟨99802137394,154618822656,2497870738,3869835264,33,15,34,16,39⟩,
⟨15492202771762,39582418599936,387742394962,990677827584,32,14,42,24,39⟩,
⟨69595762341682,158329674399744,3096637618834,7044820107264,29,15,44,30,22⟩,
⟨26258243122,38654705664,1663530706,2448880128,32,9,23,0,15⟩,
⟨16754793778,77309411328,1258028434,5804752896,20,2,33,15,13⟩,
⟨26462211634,77309411328,2514678994,7346640384,33,9,24,0,10⟩,
⟨2202218297650,4947802324992,220470493330,495338913792,20,4,39,23,9⟩,
⟨143436361358386,1266637395197952,14359832258194,126806761930752,33,17,47,31,9⟩,
⟨3787610604850,4947802324992,449408875474,587068342272,27,16,39,28,8⟩,
⟨5110131764530,9895604649984,606329110738,1174136684544,28,17,40,29,8⟩,
⟨11752863077170,79164837199872,2091757124818,14089640214528,14,2,43,31,5⟩,
⟨4672295750962,19791209299968,1108757683090,4696546738176,18,8,41,31,4⟩,
⟨10448939314,19327352832,2938764178,5435817984,15,10,31,26,3⟩,
⟨3657224613682,9895604649984,976361112082,2641807540224,29,16,40,27,3⟩,
⟨117780056455474,158329674399744,33125640878098,44530220924928,21,16,44,39,3⟩,
⟨152817770515762,316659348799488,45897097428370,95105071448064,33,17,45,29,3⟩,
⟨35893207157554,39582418599936,12776439461842,14089640214528,20,9,42,31,2⟩,
⟨3034084167730,633318697598976,2733759094546,570630428688384,24,8,46,30,1⟩]

def B (v : Fin 36) (q : ℕ) := (cell v).b+(cell v).bs*q
def D (v : Fin 36) (q : ℕ) := (cell v).d+(cell v).ds*q
private theorem base : ∀ v : Fin 36, let r:=cell v
    pair r.i r.j (9*r.b-1) r.d (9*r.bs) r.ds ∧
    pair r.k r.l r.b (9*r.d-1) r.bs (9*r.ds) ∧
    0<r.d ∧ 0<r.margin ∧ r.margin*r.d<r.b ∧ r.margin*r.ds≤r.bs ∧
    r.d%576=82 ∧ r.ds%576=0 ∧ ((v.val<13 ∧ r.b%576=82 ∧ r.bs%576=0) ∨
    (13≤v.val ∧ r.b%2304=2098 ∧ r.bs%2304=0)) := by decide +kernel

theorem contacts (v : Fin 36) (q : ℕ) :
    shortcutStep^[(cell v).i] (9*B v q-1)=shortcutStep^[(cell v).j] (D v q) ∧
    shortcutStep^[(cell v).k] (B v q)=shortcutStep^[(cell v).l] (9*D v q-1) := by
  obtain ⟨lp,hp,pos,margin,small,_⟩:=base v
  have sm := Nat.mul_pos margin pos
  have u : 0<(cell v).b := by omega
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*q)-1=(9*a-1)+(9*c)*q := by rw [Nat.mul_add,←Nat.mul_assoc];omega
  unfold B D
  rw [e _ _ u,e _ _ pos]
  exact ⟨lift lp q,lift hp q⟩

theorem rows (v : Fin 36) (q : ℕ) :
    ((B v q%576=82 ∧ v.val<13) ∨ (B v q%2304=2098 ∧ 13≤v.val)) ∧
      D v q%576=82 ∧ 0<(cell v).margin ∧ (cell v).margin*D v q<B v q := by
  obtain ⟨_,_,_,pos,small,sl,dr,dz,br⟩:=base v
  have md : D v q%576=82 := by simp [D,Nat.add_mod,Nat.mul_mod,dr,dz]
  refine ⟨?_,md,pos,?_⟩
  · rcases br with ⟨lo,x,y⟩|⟨hi,x,y⟩
    · exact Or.inl ⟨by simp [B,Nat.add_mod,Nat.mul_mod,x,y],lo⟩
    · exact Or.inr ⟨by simp [B,Nat.add_mod,Nat.mul_mod,x,y],hi⟩
  · have add:=Nat.mul_le_mul_right q sl
    unfold B D;rw [Nat.mul_add,←Nat.mul_assoc];omega

theorem nonspecial (v : Fin 36) (q : ℕ) : B v q%9437184≠6010930 := by
  have ok : ∀ i : Fin 36,(cell i).b%9437184≠6010930 ∧ (cell i).bs%9437184=0 := by decide +kernel
  obtain ⟨l,r⟩:=ok v
  simpa [B,Nat.add_mod,Nat.mul_mod,r] using l

theorem crossed {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (v : Fin 36) (q : ℕ)
    (donor : P (D v q) ↔ P (9*D v q-1)) : P (B v q) ↔ P (9*B v q-1) := by
  obtain ⟨up,low⟩:=contacts v q
  have a:=OriginalGate54Contacts.labels inv (cell v).k (B v q)
  have b:=OriginalGate54Contacts.labels inv (cell v).i (9*B v q-1)
  rw [low] at a;rw [up] at b
  exact (a.trans (OriginalGate54Contacts.labels inv _ _).symm).trans
    (donor.symm.trans ((OriginalGate54Contacts.labels inv _ _).trans b.symm))
#print axioms crossed
#print axioms rows
end CollatzConjecture.Original54Crossed
