import Collatz.Community.Ledger.Row314RebookCompSixPage000
import Collatz.Community.Ledger.Row314RebookCompSixPage001
import Collatz.Community.Ledger.Row314RebookCompSixPage002
import Collatz.Community.Ledger.Row314RebookCompSixPage003
import Collatz.Community.Ledger.Row314RebookCompSixPage004
import Collatz.Community.Ledger.Row314RebookCompSixPage005
import Collatz.Community.Ledger.Row314RebookCompSixPage006
import Collatz.Community.Ledger.Row314RebookCompSixPage007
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
import Collatz.Community.Ledger.Row314RebookCompSixPage019
import Collatz.Community.Ledger.Row314RebookCompSixPage020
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

theorem node81_0 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (946+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (946+373248*z)) :
    Q P (946+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 946+373248*z=946+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_0 inv menu _ live below
  · have e : 946+373248*z=374194+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_81 inv menu _ live below
  · have e : 946+373248*z=747442+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_162 inv menu _ live below

theorem node81_27 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (125362+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (125362+373248*z)) :
    Q P (125362+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 125362+373248*z=125362+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_27 inv menu _ live below
  · have e : 125362+373248*z=498610+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_108 inv menu _ live below
  · have e : 125362+373248*z=871858+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_189 inv menu _ live below

theorem node243_54 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (249778+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (249778+1119744*z)) :
    Q P (249778+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 249778+1119744*z=249778+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_54 inv menu _ live below
  · have e : 249778+1119744*z=1369522+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_297 inv menu _ live below
  · have e : 249778+1119744*z=2489266+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_540 inv menu _ live below

theorem node243_135 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (623026+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (623026+1119744*z)) :
    Q P (623026+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 623026+1119744*z=623026+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_135 inv menu _ live below
  · have e : 623026+1119744*z=1742770+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_378 inv menu _ live below
  · have e : 623026+1119744*z=2862514+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_621 inv menu _ live below

theorem node6561_702 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3235762+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3235762+30233088*z)) :
    Q P (3235762+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3235762+30233088*z=3235762+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_702 inv menu _ live below
  · have e : 3235762+30233088*z=33468850+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7263 inv menu _ live below
  · have e : 3235762+30233088*z=63701938+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_13824 inv menu _ live below

theorem node2187_702 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3235762+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3235762+10077696*z)) :
    Q P (3235762+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3235762+10077696*z=3235762+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_702 inv menu _ live below
  · have e : 3235762+10077696*z=13313458+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2889 inv menu _ live below
  · have e : 3235762+10077696*z=23391154+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5076 inv menu _ live below

theorem node729_702 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3235762+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3235762+3359232*z)) :
    Q P (3235762+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3235762+3359232*z=3235762+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_702 inv menu _ live below
  · have e : 3235762+3359232*z=6594994+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1431 inv menu _ live below
  · have e : 3235762+3359232*z=9954226+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2160 inv menu _ live below

theorem node243_216 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (996274+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (996274+1119744*z)) :
    Q P (996274+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 996274+1119744*z=996274+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_216 inv menu _ live below
  · have e : 996274+1119744*z=2116018+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_459 inv menu _ live below
  · have e : 996274+1119744*z=3235762+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_702 inv menu _ live below

theorem node81_54 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (249778+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (249778+373248*z)) :
    Q P (249778+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 249778+373248*z=249778+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_54 inv menu _ live below
  · have e : 249778+373248*z=623026+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_135 inv menu _ live below
  · have e : 249778+373248*z=996274+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_216 inv menu _ live below

theorem node27_0 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (946+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (946+124416*z)) :
    Q P (946+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 946+124416*z=946+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_0 inv menu _ live below
  · have e : 946+124416*z=125362+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_27 inv menu _ live below
  · have e : 946+124416*z=249778+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_54 inv menu _ live below

theorem node2187_1476 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (6802354+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (6802354+10077696*z)) :
    Q P (6802354+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6802354+10077696*z=6802354+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1476 inv menu _ live below
  · have e : 6802354+10077696*z=16880050+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3663 inv menu _ live below
  · have e : 6802354+10077696*z=26957746+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5850 inv menu _ live below

theorem node729_18 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (83890+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (83890+3359232*z)) :
    Q P (83890+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 83890+3359232*z=83890+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_18 inv menu _ live below
  · have e : 83890+3359232*z=3443122+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_747 inv menu _ live below
  · have e : 83890+3359232*z=6802354+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1476 inv menu _ live below

theorem node243_18 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (83890+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (83890+1119744*z)) :
    Q P (83890+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 83890+1119744*z=83890+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_18 inv menu _ live below
  · have e : 83890+1119744*z=1203634+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_261 inv menu _ live below
  · have e : 83890+1119744*z=2323378+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_504 inv menu _ live below

theorem node2187_99 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (457138+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (457138+10077696*z)) :
    Q P (457138+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 457138+10077696*z=457138+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_99 inv menu _ live below
  · have e : 457138+10077696*z=10534834+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2286 inv menu _ live below
  · have e : 457138+10077696*z=20612530+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4473 inv menu _ live below

theorem node729_99 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (457138+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (457138+3359232*z)) :
    Q P (457138+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 457138+3359232*z=457138+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_99 inv menu _ live below
  · have e : 457138+3359232*z=3816370+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_828 inv menu _ live below
  · have e : 457138+3359232*z=7175602+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1557 inv menu _ live below

theorem node6561_4716 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (21732274+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (21732274+30233088*z)) :
    Q P (21732274+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 21732274+30233088*z=21732274+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_4716 inv menu _ live below
  · have e : 21732274+30233088*z=51965362+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_11277 inv menu _ live below
  · have e : 21732274+30233088*z=82198450+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_17838 inv menu _ live below

theorem node2187_342 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1576882+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1576882+10077696*z)) :
    Q P (1576882+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1576882+10077696*z=1576882+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_342 inv menu _ live below
  · have e : 1576882+10077696*z=11654578+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2529 inv menu _ live below
  · have e : 1576882+10077696*z=21732274+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4716 inv menu _ live below

theorem node19683_9819 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (45246898+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (45246898+90699264*z)) :
    Q P (45246898+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 45246898+90699264*z=45246898+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_9819 inv menu _ live below
  · have e : 45246898+90699264*z=135946162+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_29502 inv menu _ live below
  · have e : 45246898+90699264*z=226645426+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_49185 inv menu _ live below

theorem node6561_3258 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (15013810+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (15013810+30233088*z)) :
    Q P (15013810+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15013810+30233088*z=15013810+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3258 inv menu _ live below
  · have e : 15013810+30233088*z=45246898+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_9819 inv menu _ live below
  · have e : 15013810+30233088*z=75479986+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_16380 inv menu _ live below

theorem node6561_5445 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (25091506+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (25091506+30233088*z)) :
    Q P (25091506+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 25091506+30233088*z=25091506+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_5445 inv menu _ live below
  · have e : 25091506+30233088*z=55324594+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_12006 inv menu _ live below
  · have e : 25091506+30233088*z=85557682+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_18567 inv menu _ live below

theorem node2187_1071 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4936114+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4936114+10077696*z)) :
    Q P (4936114+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4936114+10077696*z=4936114+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1071 inv menu _ live below
  · have e : 4936114+10077696*z=15013810+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3258 inv menu _ live below
  · have e : 4936114+10077696*z=25091506+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_5445 inv menu _ live below

theorem node6561_6174 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (28450738+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (28450738+30233088*z)) :
    Q P (28450738+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28450738+30233088*z=28450738+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_6174 inv menu _ live below
  · have e : 28450738+30233088*z=58683826+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_12735 inv menu _ live below
  · have e : 28450738+30233088*z=88916914+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_19296 inv menu _ live below

theorem node2187_1800 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (8295346+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (8295346+10077696*z)) :
    Q P (8295346+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8295346+10077696*z=8295346+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1800 inv menu _ live below
  · have e : 8295346+10077696*z=18373042+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3987 inv menu _ live below
  · have e : 8295346+10077696*z=28450738+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_6174 inv menu _ live below

theorem node729_342 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1576882+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1576882+3359232*z)) :
    Q P (1576882+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1576882+3359232*z=1576882+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_342 inv menu _ live below
  · have e : 1576882+3359232*z=4936114+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1071 inv menu _ live below
  · have e : 1576882+3359232*z=8295346+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1800 inv menu _ live below

theorem node243_99 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (457138+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (457138+1119744*z)) :
    Q P (457138+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 457138+1119744*z=457138+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_99 inv menu _ live below
  · have e : 457138+1119744*z=1576882+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_342 inv menu _ live below
  · have e : 457138+1119744*z=2696626+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_585 inv menu _ live below

theorem node6561_180 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (830386+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (830386+30233088*z)) :
    Q P (830386+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 830386+30233088*z=830386+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_180 inv menu _ live below
  · have e : 830386+30233088*z=31063474+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_6741 inv menu _ live below
  · have e : 830386+30233088*z=61296562+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_13302 inv menu _ live below

theorem node6561_4554 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (20985778+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (20985778+30233088*z)) :
    Q P (20985778+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 20985778+30233088*z=20985778+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_4554 inv menu _ live below
  · have e : 20985778+30233088*z=51218866+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_11115 inv menu _ live below
  · have e : 20985778+30233088*z=81451954+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_17676 inv menu _ live below

theorem node2187_180 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (830386+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (830386+10077696*z)) :
    Q P (830386+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 830386+10077696*z=830386+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_180 inv menu _ live below
  · have e : 830386+10077696*z=10908082+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2367 inv menu _ live below
  · have e : 830386+10077696*z=20985778+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4554 inv menu _ live below

theorem node19683_909 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4189618+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4189618+90699264*z)) :
    Q P (4189618+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4189618+90699264*z=4189618+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_909 inv menu _ live below
  · have e : 4189618+90699264*z=94888882+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_20592 inv menu _ live below
  · have e : 4189618+90699264*z=185588146+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_40275 inv menu _ live below

theorem node19683_14031 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (64655794+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (64655794+90699264*z)) :
    Q P (64655794+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 64655794+90699264*z=64655794+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_14031 inv menu _ live below
  · have e : 64655794+90699264*z=155355058+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_33714 inv menu _ live below
  · have e : 64655794+90699264*z=246054322+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_53397 inv menu _ live below

theorem node6561_909 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4189618+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4189618+30233088*z)) :
    Q P (4189618+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4189618+30233088*z=4189618+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_909 inv menu _ live below
  · have e : 4189618+30233088*z=34422706+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7470 inv menu _ live below
  · have e : 4189618+30233088*z=64655794+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_14031 inv menu _ live below

theorem node2187_909 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4189618+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4189618+10077696*z)) :
    Q P (4189618+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4189618+10077696*z=4189618+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_909 inv menu _ live below
  · have e : 4189618+10077696*z=14267314+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3096 inv menu _ live below
  · have e : 4189618+10077696*z=24345010+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5283 inv menu _ live below

theorem node729_180 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (830386+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (830386+3359232*z)) :
    Q P (830386+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 830386+3359232*z=830386+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_180 inv menu _ live below
  · have e : 830386+3359232*z=4189618+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_909 inv menu _ live below
  · have e : 830386+3359232*z=7548850+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1638 inv menu _ live below

theorem node2187_423 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1950130+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1950130+10077696*z)) :
    Q P (1950130+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1950130+10077696*z=1950130+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_423 inv menu _ live below
  · have e : 1950130+10077696*z=12027826+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2610 inv menu _ live below
  · have e : 1950130+10077696*z=22105522+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4797 inv menu _ live below

theorem node6561_4068 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (18746290+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (18746290+30233088*z)) :
    Q P (18746290+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 18746290+30233088*z=18746290+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_4068 inv menu _ live below
  · have e : 18746290+30233088*z=48979378+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10629 inv menu _ live below
  · have e : 18746290+30233088*z=79212466+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_17190 inv menu _ live below

theorem node6561_6255 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (28823986+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (28823986+30233088*z)) :
    Q P (28823986+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28823986+30233088*z=28823986+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_6255 inv menu _ live below
  · have e : 28823986+30233088*z=59057074+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_12816 inv menu _ live below
  · have e : 28823986+30233088*z=89290162+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_19377 inv menu _ live below

theorem node2187_1881 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (8668594+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (8668594+10077696*z)) :
    Q P (8668594+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8668594+10077696*z=8668594+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1881 inv menu _ live below
  · have e : 8668594+10077696*z=18746290+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4068 inv menu _ live below
  · have e : 8668594+10077696*z=28823986+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_6255 inv menu _ live below

theorem node729_423 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1950130+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1950130+3359232*z)) :
    Q P (1950130+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1950130+3359232*z=1950130+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_423 inv menu _ live below
  · have e : 1950130+3359232*z=5309362+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1152 inv menu _ live below
  · have e : 1950130+3359232*z=8668594+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1881 inv menu _ live below

theorem node729_666 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3069874+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3069874+3359232*z)) :
    Q P (3069874+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3069874+3359232*z=3069874+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_666 inv menu _ live below
  · have e : 3069874+3359232*z=6429106+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1395 inv menu _ live below
  · have e : 3069874+3359232*z=9788338+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2124 inv menu _ live below

theorem node243_180 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (830386+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (830386+1119744*z)) :
    Q P (830386+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 830386+1119744*z=830386+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_180 inv menu _ live below
  · have e : 830386+1119744*z=1950130+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_423 inv menu _ live below
  · have e : 830386+1119744*z=3069874+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_666 inv menu _ live below

theorem node81_18 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (83890+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (83890+373248*z)) :
    Q P (83890+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 83890+373248*z=83890+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_18 inv menu _ live below
  · have e : 83890+373248*z=457138+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_99 inv menu _ live below
  · have e : 83890+373248*z=830386+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_180 inv menu _ live below

theorem node243_45 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (208306+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (208306+1119744*z)) :
    Q P (208306+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 208306+1119744*z=208306+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_45 inv menu _ live below
  · have e : 208306+1119744*z=1328050+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_288 inv menu _ live below
  · have e : 208306+1119744*z=2447794+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_531 inv menu _ live below

theorem node81_45 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (208306+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (208306+373248*z)) :
    Q P (208306+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 208306+373248*z=208306+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_45 inv menu _ live below
  · have e : 208306+373248*z=581554+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_126 inv menu _ live below
  · have e : 208306+373248*z=954802+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_207 inv menu _ live below

theorem node243_72 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (332722+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (332722+1119744*z)) :
    Q P (332722+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 332722+1119744*z=332722+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_72 inv menu _ live below
  · have e : 332722+1119744*z=1452466+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_315 inv menu _ live below
  · have e : 332722+1119744*z=2572210+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_558 inv menu _ live below

theorem node19683_13761 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (63411634+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (63411634+90699264*z)) :
    Q P (63411634+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 63411634+90699264*z=63411634+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_13761 inv menu _ live below
  · have e : 63411634+90699264*z=154110898+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_33444 inv menu _ live below
  · have e : 63411634+90699264*z=244810162+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_53127 inv menu _ live below

theorem node6561_639 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2945458+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2945458+30233088*z)) :
    Q P (2945458+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2945458+30233088*z=2945458+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_639 inv menu _ live below
  · have e : 2945458+30233088*z=33178546+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7200 inv menu _ live below
  · have e : 2945458+30233088*z=63411634+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_13761 inv menu _ live below

theorem node2187_639 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2945458+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2945458+10077696*z)) :
    Q P (2945458+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2945458+10077696*z=2945458+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_639 inv menu _ live below
  · have e : 2945458+10077696*z=13023154+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2826 inv menu _ live below
  · have e : 2945458+10077696*z=23100850+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5013 inv menu _ live below

theorem node729_639 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2945458+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2945458+3359232*z)) :
    Q P (2945458+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2945458+3359232*z=2945458+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_639 inv menu _ live below
  · have e : 2945458+3359232*z=6304690+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1368 inv menu _ live below
  · have e : 2945458+3359232*z=9663922+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2097 inv menu _ live below

theorem node243_153 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (705970+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (705970+1119744*z)) :
    Q P (705970+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 705970+1119744*z=705970+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_153 inv menu _ live below
  · have e : 705970+1119744*z=1825714+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_396 inv menu _ live below
  · have e : 705970+1119744*z=2945458+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_639 inv menu _ live below

theorem node81_72 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (332722+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (332722+373248*z)) :
    Q P (332722+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 332722+373248*z=332722+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_72 inv menu _ live below
  · have e : 332722+373248*z=705970+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_153 inv menu _ live below
  · have e : 332722+373248*z=1079218+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_234 inv menu _ live below

theorem node27_18 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (83890+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (83890+124416*z)) :
    Q P (83890+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 83890+124416*z=83890+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_18 inv menu _ live below
  · have e : 83890+124416*z=208306+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_45 inv menu _ live below
  · have e : 83890+124416*z=332722+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_72 inv menu _ live below

theorem node9_0 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (946+41472*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (946+41472*z)) :
    Q P (946+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 946+41472*z=946+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_0 inv menu _ live below
  · have e : 946+41472*z=42418+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray27_9 inv menu _ live below
  · have e : 946+41472*z=83890+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_18 inv menu _ live below

end CollatzConjecture.Row314RebookCompSix
