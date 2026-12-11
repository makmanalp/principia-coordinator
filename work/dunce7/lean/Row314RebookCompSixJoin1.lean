import Collatz.Community.Ledger.Row314RebookCompSixPage000
import Collatz.Community.Ledger.Row314RebookCompSixPage001
import Collatz.Community.Ledger.Row314RebookCompSixPage002
import Collatz.Community.Ledger.Row314RebookCompSixPage004
import Collatz.Community.Ledger.Row314RebookCompSixPage005
import Collatz.Community.Ledger.Row314RebookCompSixPage006
import Collatz.Community.Ledger.Row314RebookCompSixPage007
import Collatz.Community.Ledger.Row314RebookCompSixPage008
import Collatz.Community.Ledger.Row314RebookCompSixPage009
import Collatz.Community.Ledger.Row314RebookCompSixPage011
import Collatz.Community.Ledger.Row314RebookCompSixPage013

namespace CollatzConjecture.Row314RebookCompSix
open Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node243_82 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (378802+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (378802+1119744*z)) :
    Q P (378802+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 378802+1119744*z=378802+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_82 inv menu _ live below
  · have e : 378802+1119744*z=1498546+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_325 inv menu _ live below
  · have e : 378802+1119744*z=2618290+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_568 inv menu _ live below

theorem node243_163 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (752050+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (752050+1119744*z)) :
    Q P (752050+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 752050+1119744*z=752050+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_163 inv menu _ live below
  · have e : 752050+1119744*z=1871794+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_406 inv menu _ live below
  · have e : 752050+1119744*z=2991538+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_649 inv menu _ live below

theorem node81_1 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5554+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5554+373248*z)) :
    Q P (5554+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5554+373248*z=5554+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_1 inv menu _ live below
  · have e : 5554+373248*z=378802+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_82 inv menu _ live below
  · have e : 5554+373248*z=752050+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_163 inv menu _ live below

theorem node81_55 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (254386+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (254386+373248*z)) :
    Q P (254386+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 254386+373248*z=254386+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_55 inv menu _ live below
  · have e : 254386+373248*z=627634+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_136 inv menu _ live below
  · have e : 254386+373248*z=1000882+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_217 inv menu _ live below

theorem node27_1 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5554+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5554+124416*z)) :
    Q P (5554+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5554+124416*z=5554+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_1 inv menu _ live below
  · have e : 5554+124416*z=129970+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_28 inv menu _ live below
  · have e : 5554+124416*z=254386+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_55 inv menu _ live below

theorem node729_91 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (420274+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (420274+3359232*z)) :
    Q P (420274+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 420274+3359232*z=420274+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_91 inv menu _ live below
  · have e : 420274+3359232*z=3779506+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_820 inv menu _ live below
  · have e : 420274+3359232*z=7138738+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1549 inv menu _ live below

theorem node243_91 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (420274+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (420274+1119744*z)) :
    Q P (420274+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 420274+1119744*z=420274+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_91 inv menu _ live below
  · have e : 420274+1119744*z=1540018+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_334 inv menu _ live below
  · have e : 420274+1119744*z=2659762+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_577 inv menu _ live below

theorem node81_10 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (47026+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (47026+373248*z)) :
    Q P (47026+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 47026+373248*z=47026+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_10 inv menu _ live below
  · have e : 47026+373248*z=420274+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_91 inv menu _ live below
  · have e : 47026+373248*z=793522+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_172 inv menu _ live below

theorem node27_10 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (47026+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (47026+124416*z)) :
    Q P (47026+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 47026+124416*z=47026+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_10 inv menu _ live below
  · have e : 47026+124416*z=171442+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_37 inv menu _ live below
  · have e : 47026+124416*z=295858+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_64 inv menu _ live below

theorem node27_19 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (88498+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (88498+124416*z)) :
    Q P (88498+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 88498+124416*z=88498+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_19 inv menu _ live below
  · have e : 88498+124416*z=212914+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_46 inv menu _ live below
  · have e : 88498+124416*z=337330+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_73 inv menu _ live below

theorem node9_1 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5554+41472*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5554+41472*z)) :
    Q P (5554+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5554+41472*z=5554+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_1 inv menu _ live below
  · have e : 5554+41472*z=47026+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_10 inv menu _ live below
  · have e : 5554+41472*z=88498+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_19 inv menu _ live below

end CollatzConjecture.Row314RebookCompSix
