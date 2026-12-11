import Collatz.Community.Ledger.Row314StratDirectPlus

namespace CollatzConjecture.Row314DirectSupport
open ThreeHeightSixGateCertificates
open Row314StratifiedPrice (price Keep Floor Middle)

inductive Donors : ℕ → Prop where
 | gate0 (t : ℕ) : Donors (31129325362+19327352832*t)
 | gate1 (t : ℕ) : Donors (102956847922+57982058496*t)
 | gate2 (t : ℕ) : Donors (64302142258+57982058496*t)
 | gate3 (t : ℕ) : Donors (132185465650+77309411328*t)
 | gate4 (t : ℕ) : Donors (810292663090+463856467968*t)
 | gate5 (t : ℕ) : Donors (14296163122+9663676416*t)
 | gate6 (t : ℕ) : Donors (655673840434+463856467968*t)
 | gate7 (t : ℕ) : Donors (83629495090+57982058496*t)
 | gate8 (t : ℕ) : Donors (501055017778+463856467968*t)
 | gate9 (t : ℕ) : Donors (678889313074+463856467968*t)
 | gate10 (t : ℕ) : Donors (833508135730+463856467968*t)
 | gate11 (t : ℕ) : Donors (524270490418+463856467968*t)
 | gate12 (t : ℕ) : Donors (136054711090+77309411328*t)

theorem subset_cheap {b : ℕ} (hit : Donors b) : Row314JointCheap.ExtraCheap b := by
  cases hit with
  | gate0 t =>
    refine ⟨Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (31129325362+19327352832*t)%18874368=24366898%18874368
    omega
  | gate1 t =>
    refine ⟨Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (102956847922+57982058496*t)%28311552=16044850%28311552
    omega
  | gate2 t =>
    refine ⟨Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (64302142258+57982058496*t)%28311552=34919218%28311552
    omega
  | gate3 t =>
    refine ⟨Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (132185465650+77309411328*t)%4718592=8266546%4718592
    omega
  | gate4 t =>
    refine ⟨Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (810292663090+463856467968*t)%28311552=16044850%28311552
    omega
  | gate5 t =>
    refine ⟨Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (14296163122+9663676416*t)%4718592=8266546%4718592
    omega
  | gate6 t =>
    refine ⟨Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (655673840434+463856467968*t)%28311552=34919218%28311552
    omega
  | gate7 t =>
    refine ⟨Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (83629495090+57982058496*t)%28311552=25482034%28311552
    omega
  | gate8 t =>
    refine ⟨Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (501055017778+463856467968*t)%28311552=25482034%28311552
    omega
  | gate9 t =>
    refine ⟨Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (678889313074+463856467968*t)%28311552=34919218%28311552
    omega
  | gate10 t =>
    refine ⟨Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (833508135730+463856467968*t)%28311552=16044850%28311552
    omega
  | gate11 t =>
    refine ⟨Row314JointCheap.book729_656,.of729_656,Row314JointCheap.book729_656[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (524270490418+463856467968*t)%28311552=25482034%28311552
    omega
  | gate12 t =>
    refine ⟨Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (136054711090+77309411328*t)%4718592=8266546%4718592
    omega
end CollatzConjecture.Row314DirectSupport
