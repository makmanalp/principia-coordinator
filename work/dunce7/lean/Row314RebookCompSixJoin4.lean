import Collatz.Community.Ledger.Row314RebookCompSixPage000
import Collatz.Community.Ledger.Row314RebookCompSixPage001
import Collatz.Community.Ledger.Row314RebookCompSixPage002
import Collatz.Community.Ledger.Row314RebookCompSixPage003
import Collatz.Community.Ledger.Row314RebookCompSixPage004
import Collatz.Community.Ledger.Row314RebookCompSixPage005
import Collatz.Community.Ledger.Row314RebookCompSixPage006
import Collatz.Community.Ledger.Row314RebookCompSixPage008
import Collatz.Community.Ledger.Row314RebookCompSixPage009
import Collatz.Community.Ledger.Row314RebookCompSixPage010
import Collatz.Community.Ledger.Row314RebookCompSixPage011
import Collatz.Community.Ledger.Row314RebookCompSixPage012
import Collatz.Community.Ledger.Row314RebookCompSixPage013
import Collatz.Community.Ledger.Row314RebookCompSixPage014
import Collatz.Community.Ledger.Row314RebookCompSixPage015
import Collatz.Community.Ledger.Row314RebookCompSixPage016
import Collatz.Community.Ledger.Row314RebookCompSixPage017
import Collatz.Community.Ledger.Row314RebookCompSixPage018
import Collatz.Community.Ledger.Row314RebookCompSixPage021
import Collatz.Community.Ledger.Row314RebookCompSixPage022
import Collatz.Community.Ledger.Row314RebookCompSixPage023

namespace CollatzConjecture.Row314RebookCompSix
open Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node2187_4 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19378+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19378+10077696*z)) :
    Q P (19378+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19378+10077696*z=19378+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4 inv menu _ live below
  · have e : 19378+10077696*z=10097074+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2191 inv menu _ live below
  · have e : 19378+10077696*z=20174770+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4378 inv menu _ live below

theorem node2187_1462 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (6737842+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (6737842+10077696*z)) :
    Q P (6737842+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6737842+10077696*z=6737842+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1462 inv menu _ live below
  · have e : 6737842+10077696*z=16815538+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3649 inv menu _ live below
  · have e : 6737842+10077696*z=26893234+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5836 inv menu _ live below

theorem node729_4 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19378+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19378+3359232*z)) :
    Q P (19378+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19378+3359232*z=19378+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_4 inv menu _ live below
  · have e : 19378+3359232*z=3378610+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_733 inv menu _ live below
  · have e : 19378+3359232*z=6737842+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1462 inv menu _ live below

theorem node729_247 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1139122+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1139122+3359232*z)) :
    Q P (1139122+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1139122+3359232*z=1139122+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_247 inv menu _ live below
  · have e : 1139122+3359232*z=4498354+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_976 inv menu _ live below
  · have e : 1139122+3359232*z=7857586+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1705 inv menu _ live below

theorem node729_490 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2258866+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2258866+3359232*z)) :
    Q P (2258866+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2258866+3359232*z=2258866+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_490 inv menu _ live below
  · have e : 2258866+3359232*z=5618098+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1219 inv menu _ live below
  · have e : 2258866+3359232*z=8977330+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1948 inv menu _ live below

theorem node243_4 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19378+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19378+1119744*z)) :
    Q P (19378+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19378+1119744*z=19378+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_4 inv menu _ live below
  · have e : 19378+1119744*z=1139122+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_247 inv menu _ live below
  · have e : 19378+1119744*z=2258866+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_490 inv menu _ live below

theorem node243_85 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (392626+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (392626+1119744*z)) :
    Q P (392626+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 392626+1119744*z=392626+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_85 inv menu _ live below
  · have e : 392626+1119744*z=1512370+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_328 inv menu _ live below
  · have e : 392626+1119744*z=2632114+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_571 inv menu _ live below

theorem node243_166 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (765874+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (765874+1119744*z)) :
    Q P (765874+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 765874+1119744*z=765874+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_166 inv menu _ live below
  · have e : 765874+1119744*z=1885618+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_409 inv menu _ live below
  · have e : 765874+1119744*z=3005362+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_652 inv menu _ live below

theorem node81_4 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19378+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19378+373248*z)) :
    Q P (19378+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19378+373248*z=19378+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_4 inv menu _ live below
  · have e : 19378+373248*z=392626+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_85 inv menu _ live below
  · have e : 19378+373248*z=765874+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_166 inv menu _ live below

theorem node81_31 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (143794+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (143794+373248*z)) :
    Q P (143794+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 143794+373248*z=143794+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_31 inv menu _ live below
  · have e : 143794+373248*z=517042+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_112 inv menu _ live below
  · have e : 143794+373248*z=890290+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_193 inv menu _ live below

theorem node27_4 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19378+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19378+124416*z)) :
    Q P (19378+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19378+124416*z=19378+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_4 inv menu _ live below
  · have e : 19378+124416*z=143794+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_31 inv menu _ live below
  · have e : 19378+124416*z=268210+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_58 inv menu _ live below

theorem node81_22 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (102322+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (102322+373248*z)) :
    Q P (102322+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 102322+373248*z=102322+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_22 inv menu _ live below
  · have e : 102322+373248*z=475570+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_103 inv menu _ live below
  · have e : 102322+373248*z=848818+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_184 inv menu _ live below

theorem node729_49 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (226738+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (226738+3359232*z)) :
    Q P (226738+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 226738+3359232*z=226738+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_49 inv menu _ live below
  · have e : 226738+3359232*z=3585970+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_778 inv menu _ live below
  · have e : 226738+3359232*z=6945202+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1507 inv menu _ live below

theorem node19683_9769 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (45016498+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (45016498+90699264*z)) :
    Q P (45016498+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 45016498+90699264*z=45016498+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_9769 inv menu _ live below
  · have e : 45016498+90699264*z=135715762+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_29452 inv menu _ live below
  · have e : 45016498+90699264*z=226415026+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_49135 inv menu _ live below

theorem node19683_16330 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (75249586+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (75249586+90699264*z)) :
    Q P (75249586+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 75249586+90699264*z=75249586+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_16330 inv menu _ live below
  · have e : 75249586+90699264*z=165948850+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_36013 inv menu _ live below
  · have e : 75249586+90699264*z=256648114+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_55696 inv menu _ live below

theorem node6561_3208 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (14783410+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (14783410+30233088*z)) :
    Q P (14783410+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14783410+30233088*z=14783410+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3208 inv menu _ live below
  · have e : 14783410+30233088*z=45016498+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_9769 inv menu _ live below
  · have e : 14783410+30233088*z=75249586+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_16330 inv menu _ live below

theorem node2187_1021 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4705714+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4705714+10077696*z)) :
    Q P (4705714+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4705714+10077696*z=4705714+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1021 inv menu _ live below
  · have e : 4705714+10077696*z=14783410+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3208 inv menu _ live below
  · have e : 4705714+10077696*z=24861106+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5395 inv menu _ live below

theorem node729_292 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1346482+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1346482+3359232*z)) :
    Q P (1346482+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1346482+3359232*z=1346482+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_292 inv menu _ live below
  · have e : 1346482+3359232*z=4705714+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1021 inv menu _ live below
  · have e : 1346482+3359232*z=8064946+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1750 inv menu _ live below

theorem node243_49 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (226738+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (226738+1119744*z)) :
    Q P (226738+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 226738+1119744*z=226738+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_49 inv menu _ live below
  · have e : 226738+1119744*z=1346482+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_292 inv menu _ live below
  · have e : 226738+1119744*z=2466226+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_535 inv menu _ live below

theorem node81_49 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (226738+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (226738+373248*z)) :
    Q P (226738+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 226738+373248*z=226738+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_49 inv menu _ live below
  · have e : 226738+373248*z=599986+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_130 inv menu _ live below
  · have e : 226738+373248*z=973234+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_211 inv menu _ live below

theorem node2187_76 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (351154+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (351154+10077696*z)) :
    Q P (351154+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 351154+10077696*z=351154+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_76 inv menu _ live below
  · have e : 351154+10077696*z=10428850+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2263 inv menu _ live below
  · have e : 351154+10077696*z=20506546+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4450 inv menu _ live below

theorem node6561_5908 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (27225010+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (27225010+30233088*z)) :
    Q P (27225010+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 27225010+30233088*z=27225010+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_5908 inv menu _ live below
  · have e : 27225010+30233088*z=57458098+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_12469 inv menu _ live below
  · have e : 27225010+30233088*z=87691186+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_19030 inv menu _ live below

theorem node2187_1534 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (7069618+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (7069618+10077696*z)) :
    Q P (7069618+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7069618+10077696*z=7069618+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1534 inv menu _ live below
  · have e : 7069618+10077696*z=17147314+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3721 inv menu _ live below
  · have e : 7069618+10077696*z=27225010+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_5908 inv menu _ live below

theorem node729_76 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (351154+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (351154+3359232*z)) :
    Q P (351154+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 351154+3359232*z=351154+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_76 inv menu _ live below
  · have e : 351154+3359232*z=3710386+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_805 inv menu _ live below
  · have e : 351154+3359232*z=7069618+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1534 inv menu _ live below

theorem node243_76 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (351154+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (351154+1119744*z)) :
    Q P (351154+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 351154+1119744*z=351154+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_76 inv menu _ live below
  · have e : 351154+1119744*z=1470898+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_319 inv menu _ live below
  · have e : 351154+1119744*z=2590642+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_562 inv menu _ live below

theorem node729_724 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3337138+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3337138+3359232*z)) :
    Q P (3337138+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3337138+3359232*z=3337138+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_724 inv menu _ live below
  · have e : 3337138+3359232*z=6696370+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1453 inv menu _ live below
  · have e : 3337138+3359232*z=10055602+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2182 inv menu _ live below

theorem node243_238 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1097650+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1097650+1119744*z)) :
    Q P (1097650+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1097650+1119744*z=1097650+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_238 inv menu _ live below
  · have e : 1097650+1119744*z=2217394+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_481 inv menu _ live below
  · have e : 1097650+1119744*z=3337138+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_724 inv menu _ live below

theorem node81_76 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (351154+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (351154+373248*z)) :
    Q P (351154+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 351154+373248*z=351154+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_76 inv menu _ live below
  · have e : 351154+373248*z=724402+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_157 inv menu _ live below
  · have e : 351154+373248*z=1097650+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_238 inv menu _ live below

theorem node27_22 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (102322+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (102322+124416*z)) :
    Q P (102322+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 102322+124416*z=102322+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_22 inv menu _ live below
  · have e : 102322+124416*z=226738+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_49 inv menu _ live below
  · have e : 102322+124416*z=351154+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_76 inv menu _ live below

theorem node9_4 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19378+41472*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19378+41472*z)) :
    Q P (19378+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19378+41472*z=19378+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_4 inv menu _ live below
  · have e : 19378+41472*z=60850+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray27_13 inv menu _ live below
  · have e : 19378+41472*z=102322+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_22 inv menu _ live below

end CollatzConjecture.Row314RebookCompSix
