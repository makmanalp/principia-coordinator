import Collatz.Community.Ledger.Row314RebookCompSixPage000
import Collatz.Community.Ledger.Row314RebookCompSixPage001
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
import Collatz.Community.Ledger.Row314RebookCompSixPage024

namespace CollatzConjecture.Row314RebookCompSix
open Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem node243_2 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (10162+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (10162+1119744*z)) :
    Q P (10162+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10162+1119744*z=10162+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_2 inv menu _ live below
  · have e : 10162+1119744*z=1129906+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_245 inv menu _ live below
  · have e : 10162+1119744*z=2249650+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_488 inv menu _ live below

theorem node81_2 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (10162+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (10162+373248*z)) :
    Q P (10162+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10162+373248*z=10162+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_2 inv menu _ live below
  · have e : 10162+373248*z=383410+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_83 inv menu _ live below
  · have e : 10162+373248*z=756658+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_164 inv menu _ live below

theorem node243_110 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (507826+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (507826+1119744*z)) :
    Q P (507826+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 507826+1119744*z=507826+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_110 inv menu _ live below
  · have e : 507826+1119744*z=1627570+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_353 inv menu _ live below
  · have e : 507826+1119744*z=2747314+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_596 inv menu _ live below

theorem node2187_191 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (881074+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (881074+10077696*z)) :
    Q P (881074+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 881074+10077696*z=881074+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_191 inv menu _ live below
  · have e : 881074+10077696*z=10958770+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2378 inv menu _ live below
  · have e : 881074+10077696*z=21036466+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4565 inv menu _ live below

theorem node2187_1649 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (7599538+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (7599538+10077696*z)) :
    Q P (7599538+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7599538+10077696*z=7599538+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1649 inv menu _ live below
  · have e : 7599538+10077696*z=17677234+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3836 inv menu _ live below
  · have e : 7599538+10077696*z=27754930+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_6023 inv menu _ live below

theorem node729_191 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (881074+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (881074+3359232*z)) :
    Q P (881074+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 881074+3359232*z=881074+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_191 inv menu _ live below
  · have e : 881074+3359232*z=4240306+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_920 inv menu _ live below
  · have e : 881074+3359232*z=7599538+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1649 inv menu _ live below

theorem node243_191 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (881074+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (881074+1119744*z)) :
    Q P (881074+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 881074+1119744*z=881074+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_191 inv menu _ live below
  · have e : 881074+1119744*z=2000818+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_434 inv menu _ live below
  · have e : 881074+1119744*z=3120562+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_677 inv menu _ live below

theorem node81_29 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (134578+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (134578+373248*z)) :
    Q P (134578+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 134578+373248*z=134578+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_29 inv menu _ live below
  · have e : 134578+373248*z=507826+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_110 inv menu _ live below
  · have e : 134578+373248*z=881074+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_191 inv menu _ live below

theorem node19683_56 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (258994+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (258994+90699264*z)) :
    Q P (258994+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 258994+90699264*z=258994+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_56 inv menu _ live below
  · have e : 258994+90699264*z=90958258+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_19739 inv menu _ live below
  · have e : 258994+90699264*z=181657522+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_39422 inv menu _ live below

theorem node6561_56 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (258994+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (258994+30233088*z)) :
    Q P (258994+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 258994+30233088*z=258994+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_56 inv menu _ live below
  · have e : 258994+30233088*z=30492082+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_6617 inv menu _ live below
  · have e : 258994+30233088*z=60725170+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_13178 inv menu _ live below

theorem node6561_2243 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (10336690+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (10336690+30233088*z)) :
    Q P (10336690+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10336690+30233088*z=10336690+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_2243 inv menu _ live below
  · have e : 10336690+30233088*z=40569778+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_8804 inv menu _ live below
  · have e : 10336690+30233088*z=70802866+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_15365 inv menu _ live below

theorem node6561_4430 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (20414386+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (20414386+30233088*z)) :
    Q P (20414386+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 20414386+30233088*z=20414386+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_4430 inv menu _ live below
  · have e : 20414386+30233088*z=50647474+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10991 inv menu _ live below
  · have e : 20414386+30233088*z=80880562+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_17552 inv menu _ live below

theorem node2187_56 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (258994+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (258994+10077696*z)) :
    Q P (258994+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 258994+10077696*z=258994+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_56 inv menu _ live below
  · have e : 258994+10077696*z=10336690+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_2243 inv menu _ live below
  · have e : 258994+10077696*z=20414386+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4430 inv menu _ live below

theorem node729_56 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (258994+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (258994+3359232*z)) :
    Q P (258994+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 258994+3359232*z=258994+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_56 inv menu _ live below
  · have e : 258994+3359232*z=3618226+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_785 inv menu _ live below
  · have e : 258994+3359232*z=6977458+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1514 inv menu _ live below

theorem node19683_2486 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (11456434+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (11456434+90699264*z)) :
    Q P (11456434+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11456434+90699264*z=11456434+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_2486 inv menu _ live below
  · have e : 11456434+90699264*z=102155698+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_22169 inv menu _ live below
  · have e : 11456434+90699264*z=192854962+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_41852 inv menu _ live below

theorem node19683_9047 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (41689522+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (41689522+90699264*z)) :
    Q P (41689522+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 41689522+90699264*z=41689522+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_9047 inv menu _ live below
  · have e : 41689522+90699264*z=132388786+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_28730 inv menu _ live below
  · have e : 41689522+90699264*z=223088050+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_48413 inv menu _ live below

theorem node6561_2486 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (11456434+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (11456434+30233088*z)) :
    Q P (11456434+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 11456434+30233088*z=11456434+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_2486 inv menu _ live below
  · have e : 11456434+30233088*z=41689522+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_9047 inv menu _ live below
  · have e : 11456434+30233088*z=71922610+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_15608 inv menu _ live below

theorem node19683_4673 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (21534130+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (21534130+90699264*z)) :
    Q P (21534130+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 21534130+90699264*z=21534130+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_4673 inv menu _ live below
  · have e : 21534130+90699264*z=112233394+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_24356 inv menu _ live below
  · have e : 21534130+90699264*z=202932658+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_44039 inv menu _ live below

theorem node19683_11234 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (51767218+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (51767218+90699264*z)) :
    Q P (51767218+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 51767218+90699264*z=51767218+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_11234 inv menu _ live below
  · have e : 51767218+90699264*z=142466482+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_30917 inv menu _ live below
  · have e : 51767218+90699264*z=233165746+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_50600 inv menu _ live below

theorem node6561_4673 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (21534130+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (21534130+30233088*z)) :
    Q P (21534130+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 21534130+30233088*z=21534130+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_4673 inv menu _ live below
  · have e : 21534130+30233088*z=51767218+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_11234 inv menu _ live below
  · have e : 21534130+30233088*z=82000306+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_17795 inv menu _ live below

theorem node2187_299 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1378738+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1378738+10077696*z)) :
    Q P (1378738+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1378738+10077696*z=1378738+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_299 inv menu _ live below
  · have e : 1378738+10077696*z=11456434+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_2486 inv menu _ live below
  · have e : 1378738+10077696*z=21534130+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4673 inv menu _ live below

theorem node6561_1028 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4737970+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4737970+30233088*z)) :
    Q P (4737970+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4737970+30233088*z=4737970+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_1028 inv menu _ live below
  · have e : 4737970+30233088*z=34971058+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7589 inv menu _ live below
  · have e : 4737970+30233088*z=65204146+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_14150 inv menu _ live below

theorem node6561_3215 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (14815666+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (14815666+30233088*z)) :
    Q P (14815666+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14815666+30233088*z=14815666+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3215 inv menu _ live below
  · have e : 14815666+30233088*z=45048754+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_9776 inv menu _ live below
  · have e : 14815666+30233088*z=75281842+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_16337 inv menu _ live below

theorem node2187_1028 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4737970+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4737970+10077696*z)) :
    Q P (4737970+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4737970+10077696*z=4737970+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_1028 inv menu _ live below
  · have e : 4737970+10077696*z=14815666+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3215 inv menu _ live below
  · have e : 4737970+10077696*z=24893362+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5402 inv menu _ live below

theorem node2187_1757 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (8097202+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (8097202+10077696*z)) :
    Q P (8097202+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 8097202+10077696*z=8097202+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1757 inv menu _ live below
  · have e : 8097202+10077696*z=18174898+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3944 inv menu _ live below
  · have e : 8097202+10077696*z=28252594+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_6131 inv menu _ live below

theorem node729_299 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1378738+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1378738+3359232*z)) :
    Q P (1378738+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1378738+3359232*z=1378738+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_299 inv menu _ live below
  · have e : 1378738+3359232*z=4737970+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1028 inv menu _ live below
  · have e : 1378738+3359232*z=8097202+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1757 inv menu _ live below

theorem node6561_5645 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (26013106+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (26013106+30233088*z)) :
    Q P (26013106+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 26013106+30233088*z=26013106+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_5645 inv menu _ live below
  · have e : 26013106+30233088*z=56246194+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_12206 inv menu _ live below
  · have e : 26013106+30233088*z=86479282+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_18767 inv menu _ live below

theorem node2187_1271 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5857714+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5857714+10077696*z)) :
    Q P (5857714+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5857714+10077696*z=5857714+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1271 inv menu _ live below
  · have e : 5857714+10077696*z=15935410+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3458 inv menu _ live below
  · have e : 5857714+10077696*z=26013106+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_5645 inv menu _ live below

theorem node19683_2000 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (9216946+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (9216946+90699264*z)) :
    Q P (9216946+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9216946+90699264*z=9216946+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_2000 inv menu _ live below
  · have e : 9216946+90699264*z=99916210+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_21683 inv menu _ live below
  · have e : 9216946+90699264*z=190615474+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_41366 inv menu _ live below

theorem node19683_8561 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (39450034+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (39450034+90699264*z)) :
    Q P (39450034+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 39450034+90699264*z=39450034+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_8561 inv menu _ live below
  · have e : 39450034+90699264*z=130149298+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_28244 inv menu _ live below
  · have e : 39450034+90699264*z=220848562+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_47927 inv menu _ live below

theorem node19683_15122 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (69683122+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (69683122+90699264*z)) :
    Q P (69683122+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 69683122+90699264*z=69683122+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_15122 inv menu _ live below
  · have e : 69683122+90699264*z=160382386+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_34805 inv menu _ live below
  · have e : 69683122+90699264*z=251081650+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_54488 inv menu _ live below

theorem node6561_2000 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (9216946+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (9216946+30233088*z)) :
    Q P (9216946+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9216946+30233088*z=9216946+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_2000 inv menu _ live below
  · have e : 9216946+30233088*z=39450034+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_8561 inv menu _ live below
  · have e : 9216946+30233088*z=69683122+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_15122 inv menu _ live below

theorem node19683_4187 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19294642+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19294642+90699264*z)) :
    Q P (19294642+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19294642+90699264*z=19294642+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_4187 inv menu _ live below
  · have e : 19294642+90699264*z=109993906+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_23870 inv menu _ live below
  · have e : 19294642+90699264*z=200693170+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_43553 inv menu _ live below

theorem node19683_17309 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (79760818+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (79760818+90699264*z)) :
    Q P (79760818+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 79760818+90699264*z=79760818+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_17309 inv menu _ live below
  · have e : 79760818+90699264*z=170460082+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_36992 inv menu _ live below
  · have e : 79760818+90699264*z=261159346+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_56675 inv menu _ live below

theorem node6561_4187 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19294642+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19294642+30233088*z)) :
    Q P (19294642+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19294642+30233088*z=19294642+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_4187 inv menu _ live below
  · have e : 19294642+30233088*z=49527730+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10748 inv menu _ live below
  · have e : 19294642+30233088*z=79760818+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_17309 inv menu _ live below

theorem node2187_2000 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (9216946+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (9216946+10077696*z)) :
    Q P (9216946+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9216946+10077696*z=9216946+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_2000 inv menu _ live below
  · have e : 9216946+10077696*z=19294642+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4187 inv menu _ live below
  · have e : 9216946+10077696*z=29372338+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_6374 inv menu _ live below

theorem node729_542 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2498482+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2498482+3359232*z)) :
    Q P (2498482+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2498482+3359232*z=2498482+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_542 inv menu _ live below
  · have e : 2498482+3359232*z=5857714+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1271 inv menu _ live below
  · have e : 2498482+3359232*z=9216946+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_2000 inv menu _ live below

theorem node243_56 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (258994+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (258994+1119744*z)) :
    Q P (258994+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 258994+1119744*z=258994+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_56 inv menu _ live below
  · have e : 258994+1119744*z=1378738+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_299 inv menu _ live below
  · have e : 258994+1119744*z=2498482+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_542 inv menu _ live below

theorem node243_218 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1005490+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1005490+1119744*z)) :
    Q P (1005490+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1005490+1119744*z=1005490+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_218 inv menu _ live below
  · have e : 1005490+1119744*z=2125234+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_461 inv menu _ live below
  · have e : 1005490+1119744*z=3244978+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_704 inv menu _ live below

theorem node81_56 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (258994+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (258994+373248*z)) :
    Q P (258994+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 258994+373248*z=258994+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_56 inv menu _ live below
  · have e : 258994+373248*z=632242+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_137 inv menu _ live below
  · have e : 258994+373248*z=1005490+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_218 inv menu _ live below

theorem node27_2 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (10162+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (10162+124416*z)) :
    Q P (10162+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10162+124416*z=10162+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_2 inv menu _ live below
  · have e : 10162+124416*z=134578+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_29 inv menu _ live below
  · have e : 10162+124416*z=258994+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_56 inv menu _ live below

theorem node243_92 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (424882+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (424882+1119744*z)) :
    Q P (424882+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 424882+1119744*z=424882+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_92 inv menu _ live below
  · have e : 424882+1119744*z=1544626+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_335 inv menu _ live below
  · have e : 424882+1119744*z=2664370+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_578 inv menu _ live below

theorem node243_173 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (798130+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (798130+1119744*z)) :
    Q P (798130+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 798130+1119744*z=798130+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_173 inv menu _ live below
  · have e : 798130+1119744*z=1917874+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_416 inv menu _ live below
  · have e : 798130+1119744*z=3037618+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_659 inv menu _ live below

theorem node81_11 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (51634+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (51634+373248*z)) :
    Q P (51634+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 51634+373248*z=51634+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_11 inv menu _ live below
  · have e : 51634+373248*z=424882+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_92 inv menu _ live below
  · have e : 51634+373248*z=798130+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_173 inv menu _ live below

theorem node81_38 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (176050+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (176050+373248*z)) :
    Q P (176050+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 176050+373248*z=176050+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_38 inv menu _ live below
  · have e : 176050+373248*z=549298+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_119 inv menu _ live below
  · have e : 176050+373248*z=922546+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_200 inv menu _ live below

theorem node81_65 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (300466+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (300466+373248*z)) :
    Q P (300466+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 300466+373248*z=300466+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_65 inv menu _ live below
  · have e : 300466+373248*z=673714+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_146 inv menu _ live below
  · have e : 300466+373248*z=1046962+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_227 inv menu _ live below

theorem node27_11 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (51634+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (51634+124416*z)) :
    Q P (51634+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 51634+124416*z=51634+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_11 inv menu _ live below
  · have e : 51634+124416*z=176050+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_38 inv menu _ live below
  · have e : 51634+124416*z=300466+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_65 inv menu _ live below

theorem node2187_749 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3452338+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3452338+10077696*z)) :
    Q P (3452338+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3452338+10077696*z=3452338+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_749 inv menu _ live below
  · have e : 3452338+10077696*z=13530034+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2936 inv menu _ live below
  · have e : 3452338+10077696*z=23607730+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5123 inv menu _ live below

theorem node19683_14600 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (67277746+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (67277746+90699264*z)) :
    Q P (67277746+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 67277746+90699264*z=67277746+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_14600 inv menu _ live below
  · have e : 67277746+90699264*z=157977010+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_34283 inv menu _ live below
  · have e : 67277746+90699264*z=248676274+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_53966 inv menu _ live below

theorem node6561_1478 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (6811570+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (6811570+30233088*z)) :
    Q P (6811570+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6811570+30233088*z=6811570+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_1478 inv menu _ live below
  · have e : 6811570+30233088*z=37044658+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_8039 inv menu _ live below
  · have e : 6811570+30233088*z=67277746+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_14600 inv menu _ live below

theorem node2187_1478 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (6811570+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (6811570+10077696*z)) :
    Q P (6811570+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 6811570+10077696*z=6811570+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_1478 inv menu _ live below
  · have e : 6811570+10077696*z=16889266+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3665 inv menu _ live below
  · have e : 6811570+10077696*z=26966962+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5852 inv menu _ live below

theorem node729_20 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (93106+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (93106+3359232*z)) :
    Q P (93106+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 93106+3359232*z=93106+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_20 inv menu _ live below
  · have e : 93106+3359232*z=3452338+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_749 inv menu _ live below
  · have e : 93106+3359232*z=6811570+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1478 inv menu _ live below

theorem node2187_263 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1212850+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1212850+10077696*z)) :
    Q P (1212850+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1212850+10077696*z=1212850+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_263 inv menu _ live below
  · have e : 1212850+10077696*z=11290546+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2450 inv menu _ live below
  · have e : 1212850+10077696*z=21368242+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4637 inv menu _ live below

theorem node6561_992 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4572082+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4572082+30233088*z)) :
    Q P (4572082+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4572082+30233088*z=4572082+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_992 inv menu _ live below
  · have e : 4572082+30233088*z=34805170+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7553 inv menu _ live below
  · have e : 4572082+30233088*z=65038258+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_14114 inv menu _ live below

theorem node19683_3179 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (14649778+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (14649778+90699264*z)) :
    Q P (14649778+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14649778+90699264*z=14649778+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_3179 inv menu _ live below
  · have e : 14649778+90699264*z=105349042+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_22862 inv menu _ live below
  · have e : 14649778+90699264*z=196048306+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_42545 inv menu _ live below

theorem node19683_9740 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (44882866+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (44882866+90699264*z)) :
    Q P (44882866+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 44882866+90699264*z=44882866+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_9740 inv menu _ live below
  · have e : 44882866+90699264*z=135582130+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_29423 inv menu _ live below
  · have e : 44882866+90699264*z=226281394+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_49106 inv menu _ live below

theorem node6561_3179 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (14649778+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (14649778+30233088*z)) :
    Q P (14649778+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 14649778+30233088*z=14649778+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_3179 inv menu _ live below
  · have e : 14649778+30233088*z=44882866+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_9740 inv menu _ live below
  · have e : 14649778+30233088*z=75115954+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_16301 inv menu _ live below

theorem node19683_5366 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (24727474+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (24727474+90699264*z)) :
    Q P (24727474+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 24727474+90699264*z=24727474+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_5366 inv menu _ live below
  · have e : 24727474+90699264*z=115426738+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_25049 inv menu _ live below
  · have e : 24727474+90699264*z=206126002+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_44732 inv menu _ live below

theorem node19683_11927 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (54960562+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (54960562+90699264*z)) :
    Q P (54960562+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 54960562+90699264*z=54960562+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_11927 inv menu _ live below
  · have e : 54960562+90699264*z=145659826+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_31610 inv menu _ live below
  · have e : 54960562+90699264*z=236359090+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_51293 inv menu _ live below

theorem node6561_5366 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (24727474+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (24727474+30233088*z)) :
    Q P (24727474+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 24727474+30233088*z=24727474+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_5366 inv menu _ live below
  · have e : 24727474+30233088*z=54960562+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_11927 inv menu _ live below
  · have e : 24727474+30233088*z=85193650+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_18488 inv menu _ live below

theorem node2187_992 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4572082+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4572082+10077696*z)) :
    Q P (4572082+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4572082+10077696*z=4572082+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_992 inv menu _ live below
  · have e : 4572082+10077696*z=14649778+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3179 inv menu _ live below
  · have e : 4572082+10077696*z=24727474+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_5366 inv menu _ live below

theorem node729_263 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1212850+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1212850+3359232*z)) :
    Q P (1212850+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1212850+3359232*z=1212850+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_263 inv menu _ live below
  · have e : 1212850+3359232*z=4572082+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_992 inv menu _ live below
  · have e : 1212850+3359232*z=7931314+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1721 inv menu _ live below

theorem node729_506 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2332594+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2332594+3359232*z)) :
    Q P (2332594+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2332594+3359232*z=2332594+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_506 inv menu _ live below
  · have e : 2332594+3359232*z=5691826+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1235 inv menu _ live below
  · have e : 2332594+3359232*z=9051058+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1964 inv menu _ live below

theorem node243_20 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (93106+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (93106+1119744*z)) :
    Q P (93106+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 93106+1119744*z=93106+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_20 inv menu _ live below
  · have e : 93106+1119744*z=1212850+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_263 inv menu _ live below
  · have e : 93106+1119744*z=2332594+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_506 inv menu _ live below

theorem node81_20 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (93106+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (93106+373248*z)) :
    Q P (93106+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 93106+373248*z=93106+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_20 inv menu _ live below
  · have e : 93106+373248*z=466354+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_101 inv menu _ live below
  · have e : 93106+373248*z=839602+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_182 inv menu _ live below

theorem node2187_290 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1337266+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1337266+10077696*z)) :
    Q P (1337266+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1337266+10077696*z=1337266+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_290 inv menu _ live below
  · have e : 1337266+10077696*z=11414962+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2477 inv menu _ live below
  · have e : 1337266+10077696*z=21492658+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4664 inv menu _ live below

theorem node729_290 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1337266+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1337266+3359232*z)) :
    Q P (1337266+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1337266+3359232*z=1337266+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_290 inv menu _ live below
  · have e : 1337266+3359232*z=4696498+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1019 inv menu _ live below
  · have e : 1337266+3359232*z=8055730+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1748 inv menu _ live below

theorem node729_533 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2457010+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2457010+3359232*z)) :
    Q P (2457010+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2457010+3359232*z=2457010+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_533 inv menu _ live below
  · have e : 2457010+3359232*z=5816242+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1262 inv menu _ live below
  · have e : 2457010+3359232*z=9175474+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1991 inv menu _ live below

theorem node243_47 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (217522+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (217522+1119744*z)) :
    Q P (217522+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 217522+1119744*z=217522+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_47 inv menu _ live below
  · have e : 217522+1119744*z=1337266+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_290 inv menu _ live below
  · have e : 217522+1119744*z=2457010+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_533 inv menu _ live below

theorem node2187_1100 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5069746+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5069746+10077696*z)) :
    Q P (5069746+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5069746+10077696*z=5069746+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1100 inv menu _ live below
  · have e : 5069746+10077696*z=15147442+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3287 inv menu _ live below
  · have e : 5069746+10077696*z=25225138+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5474 inv menu _ live below

theorem node729_371 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1710514+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1710514+3359232*z)) :
    Q P (1710514+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1710514+3359232*z=1710514+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_371 inv menu _ live below
  · have e : 1710514+3359232*z=5069746+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1100 inv menu _ live below
  · have e : 1710514+3359232*z=8428978+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1829 inv menu _ live below

theorem node243_128 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (590770+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (590770+1119744*z)) :
    Q P (590770+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 590770+1119744*z=590770+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_128 inv menu _ live below
  · have e : 590770+1119744*z=1710514+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_371 inv menu _ live below
  · have e : 590770+1119744*z=2830258+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_614 inv menu _ live below

theorem node243_209 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (964018+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (964018+1119744*z)) :
    Q P (964018+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 964018+1119744*z=964018+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_209 inv menu _ live below
  · have e : 964018+1119744*z=2083762+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_452 inv menu _ live below
  · have e : 964018+1119744*z=3203506+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_695 inv menu _ live below

theorem node81_47 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (217522+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (217522+373248*z)) :
    Q P (217522+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 217522+373248*z=217522+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_47 inv menu _ live below
  · have e : 217522+373248*z=590770+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_128 inv menu _ live below
  · have e : 217522+373248*z=964018+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_209 inv menu _ live below

theorem node729_317 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1461682+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1461682+3359232*z)) :
    Q P (1461682+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1461682+3359232*z=1461682+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_317 inv menu _ live below
  · have e : 1461682+3359232*z=4820914+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1046 inv menu _ live below
  · have e : 1461682+3359232*z=8180146+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1775 inv menu _ live below

theorem node6561_560 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2581426+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2581426+30233088*z)) :
    Q P (2581426+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2581426+30233088*z=2581426+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_560 inv menu _ live below
  · have e : 2581426+30233088*z=32814514+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7121 inv menu _ live below
  · have e : 2581426+30233088*z=63047602+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_13682 inv menu _ live below

theorem node2187_560 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2581426+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2581426+10077696*z)) :
    Q P (2581426+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2581426+10077696*z=2581426+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_560 inv menu _ live below
  · have e : 2581426+10077696*z=12659122+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2747 inv menu _ live below
  · have e : 2581426+10077696*z=22736818+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4934 inv menu _ live below

theorem node2187_2018 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (9299890+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (9299890+10077696*z)) :
    Q P (9299890+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9299890+10077696*z=9299890+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2018 inv menu _ live below
  · have e : 9299890+10077696*z=19377586+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4205 inv menu _ live below
  · have e : 9299890+10077696*z=29455282+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_6392 inv menu _ live below

theorem node729_560 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2581426+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2581426+3359232*z)) :
    Q P (2581426+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2581426+3359232*z=2581426+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_560 inv menu _ live below
  · have e : 2581426+3359232*z=5940658+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1289 inv menu _ live below
  · have e : 2581426+3359232*z=9299890+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_2018 inv menu _ live below

theorem node243_74 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (341938+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (341938+1119744*z)) :
    Q P (341938+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 341938+1119744*z=341938+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_74 inv menu _ live below
  · have e : 341938+1119744*z=1461682+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_317 inv menu _ live below
  · have e : 341938+1119744*z=2581426+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_560 inv menu _ live below

theorem node243_155 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (715186+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (715186+1119744*z)) :
    Q P (715186+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 715186+1119744*z=715186+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_155 inv menu _ live below
  · have e : 715186+1119744*z=1834930+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_398 inv menu _ live below
  · have e : 715186+1119744*z=2954674+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_641 inv menu _ live below

theorem node81_74 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (341938+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (341938+373248*z)) :
    Q P (341938+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 341938+373248*z=341938+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_74 inv menu _ live below
  · have e : 341938+373248*z=715186+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_155 inv menu _ live below
  · have e : 341938+373248*z=1088434+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_236 inv menu _ live below

theorem node27_20 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (93106+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (93106+124416*z)) :
    Q P (93106+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 93106+124416*z=93106+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_20 inv menu _ live below
  · have e : 93106+124416*z=217522+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_47 inv menu _ live below
  · have e : 93106+124416*z=341938+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_74 inv menu _ live below

theorem node9_2 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (10162+41472*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (10162+41472*z)) :
    Q P (10162+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 10162+41472*z=10162+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_2 inv menu _ live below
  · have e : 10162+41472*z=51634+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_11 inv menu _ live below
  · have e : 10162+41472*z=93106+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_20 inv menu _ live below

end CollatzConjecture.Row314RebookCompSix
