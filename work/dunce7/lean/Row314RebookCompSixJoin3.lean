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
import Collatz.Community.Ledger.Row314RebookCompSixPage023

namespace CollatzConjecture.Row314RebookCompSix
open Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node729_651 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3000754+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3000754+3359232*z)) :
    Q P (3000754+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3000754+3359232*z=3000754+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_651 inv menu _ live below
  · have e : 3000754+3359232*z=6359986+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1380 inv menu _ live below
  · have e : 3000754+3359232*z=9719218+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2109 inv menu _ live below

theorem node243_165 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (761266+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (761266+1119744*z)) :
    Q P (761266+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 761266+1119744*z=761266+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_165 inv menu _ live below
  · have e : 761266+1119744*z=1881010+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_408 inv menu _ live below
  · have e : 761266+1119744*z=3000754+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_651 inv menu _ live below

theorem node81_3 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (14770+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (14770+373248*z)) :
    Q P (14770+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14770+373248*z=14770+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_3 inv menu _ live below
  · have e : 14770+373248*z=388018+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_84 inv menu _ live below
  · have e : 14770+373248*z=761266+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_165 inv menu _ live below

theorem node243_111 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (512434+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (512434+1119744*z)) :
    Q P (512434+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 512434+1119744*z=512434+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_111 inv menu _ live below
  · have e : 512434+1119744*z=1632178+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_354 inv menu _ live below
  · have e : 512434+1119744*z=2751922+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_597 inv menu _ live below

theorem node243_192 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (885682+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (885682+1119744*z)) :
    Q P (885682+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 885682+1119744*z=885682+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_192 inv menu _ live below
  · have e : 885682+1119744*z=2005426+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_435 inv menu _ live below
  · have e : 885682+1119744*z=3125170+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_678 inv menu _ live below

theorem node81_30 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (139186+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (139186+373248*z)) :
    Q P (139186+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 139186+373248*z=139186+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_30 inv menu _ live below
  · have e : 139186+373248*z=512434+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_111 inv menu _ live below
  · have e : 139186+373248*z=885682+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_192 inv menu _ live below

theorem node243_57 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (263602+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (263602+1119744*z)) :
    Q P (263602+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 263602+1119744*z=263602+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_57 inv menu _ live below
  · have e : 263602+1119744*z=1383346+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_300 inv menu _ live below
  · have e : 263602+1119744*z=2503090+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_543 inv menu _ live below

theorem node729_138 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (636850+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (636850+3359232*z)) :
    Q P (636850+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 636850+3359232*z=636850+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_138 inv menu _ live below
  · have e : 636850+3359232*z=3996082+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_867 inv menu _ live below
  · have e : 636850+3359232*z=7355314+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1596 inv menu _ live below

theorem node2187_1110 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5115826+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5115826+10077696*z)) :
    Q P (5115826+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5115826+10077696*z=5115826+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1110 inv menu _ live below
  · have e : 5115826+10077696*z=15193522+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3297 inv menu _ live below
  · have e : 5115826+10077696*z=25271218+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5484 inv menu _ live below

theorem node729_381 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1756594+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1756594+3359232*z)) :
    Q P (1756594+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1756594+3359232*z=1756594+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_381 inv menu _ live below
  · have e : 1756594+3359232*z=5115826+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1110 inv menu _ live below
  · have e : 1756594+3359232*z=8475058+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1839 inv menu _ live below

theorem node243_138 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (636850+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (636850+1119744*z)) :
    Q P (636850+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 636850+1119744*z=636850+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_138 inv menu _ live below
  · have e : 636850+1119744*z=1756594+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_381 inv menu _ live below
  · have e : 636850+1119744*z=2876338+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_624 inv menu _ live below

theorem node243_219 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1010098+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1010098+1119744*z)) :
    Q P (1010098+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1010098+1119744*z=1010098+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_219 inv menu _ live below
  · have e : 1010098+1119744*z=2129842+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_462 inv menu _ live below
  · have e : 1010098+1119744*z=3249586+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_705 inv menu _ live below

theorem node81_57 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (263602+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (263602+373248*z)) :
    Q P (263602+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 263602+373248*z=263602+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_57 inv menu _ live below
  · have e : 263602+373248*z=636850+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_138 inv menu _ live below
  · have e : 263602+373248*z=1010098+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_219 inv menu _ live below

theorem node27_3 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (14770+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (14770+124416*z)) :
    Q P (14770+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14770+124416*z=14770+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_3 inv menu _ live below
  · have e : 14770+124416*z=139186+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_30 inv menu _ live below
  · have e : 14770+124416*z=263602+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_57 inv menu _ live below

theorem node6561_3657 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (16852402+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (16852402+30233088*z)) :
    Q P (16852402+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 16852402+30233088*z=16852402+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3657 inv menu _ live below
  · have e : 16852402+30233088*z=47085490+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10218 inv menu _ live below
  · have e : 16852402+30233088*z=77318578+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_16779 inv menu _ live below

theorem node2187_1470 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (6774706+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (6774706+10077696*z)) :
    Q P (6774706+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6774706+10077696*z=6774706+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1470 inv menu _ live below
  · have e : 6774706+10077696*z=16852402+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3657 inv menu _ live below
  · have e : 6774706+10077696*z=26930098+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5844 inv menu _ live below

theorem node729_12 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (56242+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (56242+3359232*z)) :
    Q P (56242+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 56242+3359232*z=56242+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_12 inv menu _ live below
  · have e : 56242+3359232*z=3415474+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_741 inv menu _ live below
  · have e : 56242+3359232*z=6774706+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1470 inv menu _ live below

theorem node243_12 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (56242+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (56242+1119744*z)) :
    Q P (56242+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 56242+1119744*z=56242+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_12 inv menu _ live below
  · have e : 56242+1119744*z=1175986+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_255 inv menu _ live below
  · have e : 56242+1119744*z=2295730+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_498 inv menu _ live below

theorem node243_93 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (429490+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (429490+1119744*z)) :
    Q P (429490+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 429490+1119744*z=429490+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_93 inv menu _ live below
  · have e : 429490+1119744*z=1549234+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_336 inv menu _ live below
  · have e : 429490+1119744*z=2668978+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_579 inv menu _ live below

theorem node243_174 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (802738+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (802738+1119744*z)) :
    Q P (802738+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 802738+1119744*z=802738+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_174 inv menu _ live below
  · have e : 802738+1119744*z=1922482+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_417 inv menu _ live below
  · have e : 802738+1119744*z=3042226+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_660 inv menu _ live below

theorem node81_12 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (56242+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (56242+373248*z)) :
    Q P (56242+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 56242+373248*z=56242+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_12 inv menu _ live below
  · have e : 56242+373248*z=429490+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_93 inv menu _ live below
  · have e : 56242+373248*z=802738+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_174 inv menu _ live below

theorem node6561_120 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (553906+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (553906+30233088*z)) :
    Q P (553906+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 553906+30233088*z=553906+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_120 inv menu _ live below
  · have e : 553906+30233088*z=30786994+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_6681 inv menu _ live below
  · have e : 553906+30233088*z=61020082+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_13242 inv menu _ live below

theorem node2187_120 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (553906+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (553906+10077696*z)) :
    Q P (553906+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 553906+10077696*z=553906+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_120 inv menu _ live below
  · have e : 553906+10077696*z=10631602+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2307 inv menu _ live below
  · have e : 553906+10077696*z=20709298+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4494 inv menu _ live below

theorem node729_120 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (553906+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (553906+3359232*z)) :
    Q P (553906+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 553906+3359232*z=553906+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_120 inv menu _ live below
  · have e : 553906+3359232*z=3913138+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_849 inv menu _ live below
  · have e : 553906+3359232*z=7272370+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1578 inv menu _ live below

theorem node6561_1092 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5032882+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5032882+30233088*z)) :
    Q P (5032882+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5032882+30233088*z=5032882+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_1092 inv menu _ live below
  · have e : 5032882+30233088*z=35265970+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7653 inv menu _ live below
  · have e : 5032882+30233088*z=65499058+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_14214 inv menu _ live below

theorem node6561_3279 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (15110578+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (15110578+30233088*z)) :
    Q P (15110578+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 15110578+30233088*z=15110578+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3279 inv menu _ live below
  · have e : 15110578+30233088*z=45343666+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_9840 inv menu _ live below
  · have e : 15110578+30233088*z=75576754+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_16401 inv menu _ live below

theorem node2187_1092 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5032882+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5032882+10077696*z)) :
    Q P (5032882+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5032882+10077696*z=5032882+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_1092 inv menu _ live below
  · have e : 5032882+10077696*z=15110578+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3279 inv menu _ live below
  · have e : 5032882+10077696*z=25188274+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5466 inv menu _ live below

theorem node729_363 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1673650+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1673650+3359232*z)) :
    Q P (1673650+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1673650+3359232*z=1673650+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_363 inv menu _ live below
  · have e : 1673650+3359232*z=5032882+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1092 inv menu _ live below
  · have e : 1673650+3359232*z=8392114+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1821 inv menu _ live below

theorem node243_120 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (553906+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (553906+1119744*z)) :
    Q P (553906+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 553906+1119744*z=553906+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_120 inv menu _ live below
  · have e : 553906+1119744*z=1673650+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_363 inv menu _ live below
  · have e : 553906+1119744*z=2793394+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_606 inv menu _ live below

theorem node81_39 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (180658+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (180658+373248*z)) :
    Q P (180658+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 180658+373248*z=180658+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_39 inv menu _ live below
  · have e : 180658+373248*z=553906+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_120 inv menu _ live below
  · have e : 180658+373248*z=927154+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_201 inv menu _ live below

theorem node81_66 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (305074+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (305074+373248*z)) :
    Q P (305074+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 305074+373248*z=305074+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_66 inv menu _ live below
  · have e : 305074+373248*z=678322+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_147 inv menu _ live below
  · have e : 305074+373248*z=1051570+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_228 inv menu _ live below

theorem node27_12 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (56242+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (56242+124416*z)) :
    Q P (56242+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 56242+124416*z=56242+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_12 inv menu _ live below
  · have e : 56242+124416*z=180658+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_39 inv menu _ live below
  · have e : 56242+124416*z=305074+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_66 inv menu _ live below

theorem node729_21 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (97714+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (97714+3359232*z)) :
    Q P (97714+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 97714+3359232*z=97714+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_21 inv menu _ live below
  · have e : 97714+3359232*z=3456946+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_750 inv menu _ live below
  · have e : 97714+3359232*z=6816178+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1479 inv menu _ live below

theorem node243_21 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (97714+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (97714+1119744*z)) :
    Q P (97714+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 97714+1119744*z=97714+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_21 inv menu _ live below
  · have e : 97714+1119744*z=1217458+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_264 inv menu _ live below
  · have e : 97714+1119744*z=2337202+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_507 inv menu _ live below

theorem node81_21 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (97714+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (97714+373248*z)) :
    Q P (97714+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 97714+373248*z=97714+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_21 inv menu _ live below
  · have e : 97714+373248*z=470962+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_102 inv menu _ live below
  · have e : 97714+373248*z=844210+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_183 inv menu _ live below

theorem node2187_858 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3954610+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3954610+10077696*z)) :
    Q P (3954610+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3954610+10077696*z=3954610+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_858 inv menu _ live below
  · have e : 3954610+10077696*z=14032306+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3045 inv menu _ live below
  · have e : 3954610+10077696*z=24110002+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5232 inv menu _ live below

theorem node729_129 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (595378+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (595378+3359232*z)) :
    Q P (595378+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 595378+3359232*z=595378+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_129 inv menu _ live below
  · have e : 595378+3359232*z=3954610+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_858 inv menu _ live below
  · have e : 595378+3359232*z=7313842+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1587 inv menu _ live below

theorem node729_372 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1715122+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1715122+3359232*z)) :
    Q P (1715122+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1715122+3359232*z=1715122+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_372 inv menu _ live below
  · have e : 1715122+3359232*z=5074354+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1101 inv menu _ live below
  · have e : 1715122+3359232*z=8433586+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1830 inv menu _ live below

theorem node243_129 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (595378+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (595378+1119744*z)) :
    Q P (595378+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 595378+1119744*z=595378+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_129 inv menu _ live below
  · have e : 595378+1119744*z=1715122+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_372 inv menu _ live below
  · have e : 595378+1119744*z=2834866+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_615 inv menu _ live below

theorem node81_48 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (222130+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (222130+373248*z)) :
    Q P (222130+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 222130+373248*z=222130+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_48 inv menu _ live below
  · have e : 222130+373248*z=595378+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_129 inv menu _ live below
  · have e : 222130+373248*z=968626+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_210 inv menu _ live below

theorem node2187_1047 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4825522+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4825522+10077696*z)) :
    Q P (4825522+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4825522+10077696*z=4825522+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1047 inv menu _ live below
  · have e : 4825522+10077696*z=14903218+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3234 inv menu _ live below
  · have e : 4825522+10077696*z=24980914+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5421 inv menu _ live below

theorem node729_318 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1466290+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1466290+3359232*z)) :
    Q P (1466290+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1466290+3359232*z=1466290+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_318 inv menu _ live below
  · have e : 1466290+3359232*z=4825522+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1047 inv menu _ live below
  · have e : 1466290+3359232*z=8184754+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1776 inv menu _ live below

theorem node6561_2748 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (12663730+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (12663730+30233088*z)) :
    Q P (12663730+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12663730+30233088*z=12663730+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_2748 inv menu _ live below
  · have e : 12663730+30233088*z=42896818+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_9309 inv menu _ live below
  · have e : 12663730+30233088*z=73129906+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_15870 inv menu _ live below

theorem node2187_561 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2586034+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2586034+10077696*z)) :
    Q P (2586034+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2586034+10077696*z=2586034+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_561 inv menu _ live below
  · have e : 2586034+10077696*z=12663730+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_2748 inv menu _ live below
  · have e : 2586034+10077696*z=22741426+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4935 inv menu _ live below

theorem node729_561 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2586034+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2586034+3359232*z)) :
    Q P (2586034+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2586034+3359232*z=2586034+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_561 inv menu _ live below
  · have e : 2586034+3359232*z=5945266+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1290 inv menu _ live below
  · have e : 2586034+3359232*z=9304498+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2019 inv menu _ live below

theorem node243_75 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (346546+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (346546+1119744*z)) :
    Q P (346546+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 346546+1119744*z=346546+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_75 inv menu _ live below
  · have e : 346546+1119744*z=1466290+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_318 inv menu _ live below
  · have e : 346546+1119744*z=2586034+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_561 inv menu _ live below

theorem node243_156 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (719794+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (719794+1119744*z)) :
    Q P (719794+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 719794+1119744*z=719794+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_156 inv menu _ live below
  · have e : 719794+1119744*z=1839538+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_399 inv menu _ live below
  · have e : 719794+1119744*z=2959282+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_642 inv menu _ live below

theorem node6561_1695 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (7811506+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (7811506+30233088*z)) :
    Q P (7811506+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7811506+30233088*z=7811506+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_1695 inv menu _ live below
  · have e : 7811506+30233088*z=38044594+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_8256 inv menu _ live below
  · have e : 7811506+30233088*z=68277682+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_14817 inv menu _ live below

theorem node6561_3882 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (17889202+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (17889202+30233088*z)) :
    Q P (17889202+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 17889202+30233088*z=17889202+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3882 inv menu _ live below
  · have e : 17889202+30233088*z=48122290+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10443 inv menu _ live below
  · have e : 17889202+30233088*z=78355378+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_17004 inv menu _ live below

theorem node6561_6069 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (27966898+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (27966898+30233088*z)) :
    Q P (27966898+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 27966898+30233088*z=27966898+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_6069 inv menu _ live below
  · have e : 27966898+30233088*z=58199986+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_12630 inv menu _ live below
  · have e : 27966898+30233088*z=88433074+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_19191 inv menu _ live below

theorem node2187_1695 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (7811506+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (7811506+10077696*z)) :
    Q P (7811506+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7811506+10077696*z=7811506+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_1695 inv menu _ live below
  · have e : 7811506+10077696*z=17889202+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3882 inv menu _ live below
  · have e : 7811506+10077696*z=27966898+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_6069 inv menu _ live below

theorem node729_237 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1093042+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1093042+3359232*z)) :
    Q P (1093042+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1093042+3359232*z=1093042+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_237 inv menu _ live below
  · have e : 1093042+3359232*z=4452274+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_966 inv menu _ live below
  · have e : 1093042+3359232*z=7811506+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1695 inv menu _ live below

theorem node243_237 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1093042+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1093042+1119744*z)) :
    Q P (1093042+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1093042+1119744*z=1093042+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_237 inv menu _ live below
  · have e : 1093042+1119744*z=2212786+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_480 inv menu _ live below
  · have e : 1093042+1119744*z=3332530+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_723 inv menu _ live below

theorem node81_75 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (346546+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (346546+373248*z)) :
    Q P (346546+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 346546+373248*z=346546+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_75 inv menu _ live below
  · have e : 346546+373248*z=719794+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_156 inv menu _ live below
  · have e : 346546+373248*z=1093042+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_237 inv menu _ live below

theorem node27_21 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (97714+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (97714+124416*z)) :
    Q P (97714+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 97714+124416*z=97714+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_21 inv menu _ live below
  · have e : 97714+124416*z=222130+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_48 inv menu _ live below
  · have e : 97714+124416*z=346546+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_75 inv menu _ live below

theorem node9_3 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (14770+41472*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (14770+41472*z)) :
    Q P (14770+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14770+41472*z=14770+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_3 inv menu _ live below
  · have e : 14770+41472*z=56242+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_12 inv menu _ live below
  · have e : 14770+41472*z=97714+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_21 inv menu _ live below

end CollatzConjecture.Row314RebookCompSix
