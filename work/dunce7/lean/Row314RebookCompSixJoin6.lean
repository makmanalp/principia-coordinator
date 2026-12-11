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

theorem node6561_1221 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5627314+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5627314+30233088*z)) :
    Q P (5627314+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5627314+30233088*z=5627314+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_1221 inv menu _ live below
  · have e : 5627314+30233088*z=35860402+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7782 inv menu _ live below
  · have e : 5627314+30233088*z=66093490+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_14343 inv menu _ live below

theorem node2187_1221 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (5627314+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (5627314+10077696*z)) :
    Q P (5627314+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 5627314+10077696*z=5627314+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_1221 inv menu _ live below
  · have e : 5627314+10077696*z=15705010+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3408 inv menu _ live below
  · have e : 5627314+10077696*z=25782706+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5595 inv menu _ live below

theorem node729_492 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2268082+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2268082+3359232*z)) :
    Q P (2268082+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2268082+3359232*z=2268082+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_492 inv menu _ live below
  · have e : 2268082+3359232*z=5627314+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1221 inv menu _ live below
  · have e : 2268082+3359232*z=8986546+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1950 inv menu _ live below

theorem node243_6 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (28594+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (28594+1119744*z)) :
    Q P (28594+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28594+1119744*z=28594+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_6 inv menu _ live below
  · have e : 28594+1119744*z=1148338+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_249 inv menu _ live below
  · have e : 28594+1119744*z=2268082+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_492 inv menu _ live below

theorem node243_87 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (401842+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (401842+1119744*z)) :
    Q P (401842+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 401842+1119744*z=401842+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_87 inv menu _ live below
  · have e : 401842+1119744*z=1521586+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_330 inv menu _ live below
  · have e : 401842+1119744*z=2641330+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_573 inv menu _ live below

theorem node243_168 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (775090+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (775090+1119744*z)) :
    Q P (775090+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 775090+1119744*z=775090+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_168 inv menu _ live below
  · have e : 775090+1119744*z=1894834+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_411 inv menu _ live below
  · have e : 775090+1119744*z=3014578+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_654 inv menu _ live below

theorem node81_6 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (28594+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (28594+373248*z)) :
    Q P (28594+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28594+373248*z=28594+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_6 inv menu _ live below
  · have e : 28594+373248*z=401842+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_87 inv menu _ live below
  · have e : 28594+373248*z=775090+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_168 inv menu _ live below

theorem node6561_3030 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (13963186+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (13963186+30233088*z)) :
    Q P (13963186+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 13963186+30233088*z=13963186+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3030 inv menu _ live below
  · have e : 13963186+30233088*z=44196274+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_9591 inv menu _ live below
  · have e : 13963186+30233088*z=74429362+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_16152 inv menu _ live below

theorem node2187_843 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (3885490+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (3885490+10077696*z)) :
    Q P (3885490+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 3885490+10077696*z=3885490+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_843 inv menu _ live below
  · have e : 3885490+10077696*z=13963186+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3030 inv menu _ live below
  · have e : 3885490+10077696*z=24040882+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5217 inv menu _ live below

theorem node729_114 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (526258+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (526258+3359232*z)) :
    Q P (526258+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 526258+3359232*z=526258+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_114 inv menu _ live below
  · have e : 526258+3359232*z=3885490+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_843 inv menu _ live below
  · have e : 526258+3359232*z=7244722+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1572 inv menu _ live below

theorem node2187_600 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2765746+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2765746+10077696*z)) :
    Q P (2765746+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2765746+10077696*z=2765746+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_600 inv menu _ live below
  · have e : 2765746+10077696*z=12843442+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2787 inv menu _ live below
  · have e : 2765746+10077696*z=22921138+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4974 inv menu _ live below

theorem node729_600 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2765746+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2765746+3359232*z)) :
    Q P (2765746+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2765746+3359232*z=2765746+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_600 inv menu _ live below
  · have e : 2765746+3359232*z=6124978+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1329 inv menu _ live below
  · have e : 2765746+3359232*z=9484210+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2058 inv menu _ live below

theorem node243_114 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (526258+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (526258+1119744*z)) :
    Q P (526258+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 526258+1119744*z=526258+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_114 inv menu _ live below
  · have e : 526258+1119744*z=1646002+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_357 inv menu _ live below
  · have e : 526258+1119744*z=2765746+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_600 inv menu _ live below

theorem node81_33 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (153010+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (153010+373248*z)) :
    Q P (153010+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 153010+373248*z=153010+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_33 inv menu _ live below
  · have e : 153010+373248*z=526258+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_114 inv menu _ live below
  · have e : 153010+373248*z=899506+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_195 inv menu _ live below

theorem node243_60 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (277426+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (277426+1119744*z)) :
    Q P (277426+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 277426+1119744*z=277426+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_60 inv menu _ live below
  · have e : 277426+1119744*z=1397170+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_303 inv menu _ live below
  · have e : 277426+1119744*z=2516914+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_546 inv menu _ live below

theorem node243_141 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (650674+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (650674+1119744*z)) :
    Q P (650674+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 650674+1119744*z=650674+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_141 inv menu _ live below
  · have e : 650674+1119744*z=1770418+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_384 inv menu _ live below
  · have e : 650674+1119744*z=2890162+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_627 inv menu _ live below

theorem node81_60 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (277426+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (277426+373248*z)) :
    Q P (277426+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 277426+373248*z=277426+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_60 inv menu _ live below
  · have e : 277426+373248*z=650674+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_141 inv menu _ live below
  · have e : 277426+373248*z=1023922+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_222 inv menu _ live below

theorem node27_6 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (28594+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (28594+124416*z)) :
    Q P (28594+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28594+124416*z=28594+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_6 inv menu _ live below
  · have e : 28594+124416*z=153010+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_33 inv menu _ live below
  · have e : 28594+124416*z=277426+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_60 inv menu _ live below

theorem node729_15 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (70066+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (70066+3359232*z)) :
    Q P (70066+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 70066+3359232*z=70066+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_15 inv menu _ live below
  · have e : 70066+3359232*z=3429298+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_744 inv menu _ live below
  · have e : 70066+3359232*z=6788530+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1473 inv menu _ live below

theorem node2187_258 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1189810+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1189810+10077696*z)) :
    Q P (1189810+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1189810+10077696*z=1189810+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_258 inv menu _ live below
  · have e : 1189810+10077696*z=11267506+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_2445 inv menu _ live below
  · have e : 1189810+10077696*z=21345202+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_4632 inv menu _ live below

theorem node2187_987 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (4549042+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (4549042+10077696*z)) :
    Q P (4549042+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 4549042+10077696*z=4549042+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_987 inv menu _ live below
  · have e : 4549042+10077696*z=14626738+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_3174 inv menu _ live below
  · have e : 4549042+10077696*z=24704434+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_5361 inv menu _ live below

theorem node19683_1716 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (7908274+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (7908274+90699264*z)) :
    Q P (7908274+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7908274+90699264*z=7908274+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_1716 inv menu _ live below
  · have e : 7908274+90699264*z=98607538+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_21399 inv menu _ live below
  · have e : 7908274+90699264*z=189306802+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_41082 inv menu _ live below

theorem node19683_14838 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (68374450+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (68374450+90699264*z)) :
    Q P (68374450+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 68374450+90699264*z=68374450+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_14838 inv menu _ live below
  · have e : 68374450+90699264*z=159073714+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_34521 inv menu _ live below
  · have e : 68374450+90699264*z=249772978+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_54204 inv menu _ live below

theorem node6561_1716 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (7908274+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (7908274+30233088*z)) :
    Q P (7908274+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7908274+30233088*z=7908274+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_1716 inv menu _ live below
  · have e : 7908274+30233088*z=38141362+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_8277 inv menu _ live below
  · have e : 7908274+30233088*z=68374450+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_14838 inv menu _ live below

theorem node19683_17025 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (78452146+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (78452146+90699264*z)) :
    Q P (78452146+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 78452146+90699264*z=78452146+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_17025 inv menu _ live below
  · have e : 78452146+90699264*z=169151410+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_36708 inv menu _ live below
  · have e : 78452146+90699264*z=259850674+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_56391 inv menu _ live below

theorem node6561_3903 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (17985970+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (17985970+30233088*z)) :
    Q P (17985970+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 17985970+30233088*z=17985970+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3903 inv menu _ live below
  · have e : 17985970+30233088*z=48219058+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10464 inv menu _ live below
  · have e : 17985970+30233088*z=78452146+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_17025 inv menu _ live below

theorem node19683_6090 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (28063666+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (28063666+90699264*z)) :
    Q P (28063666+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28063666+90699264*z=28063666+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_6090 inv menu _ live below
  · have e : 28063666+90699264*z=118762930+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_25773 inv menu _ live below
  · have e : 28063666+90699264*z=209462194+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_45456 inv menu _ live below

theorem node19683_12651 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (58296754+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (58296754+90699264*z)) :
    Q P (58296754+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 58296754+90699264*z=58296754+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_12651 inv menu _ live below
  · have e : 58296754+90699264*z=148996018+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_32334 inv menu _ live below
  · have e : 58296754+90699264*z=239695282+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_52017 inv menu _ live below

theorem node6561_6090 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (28063666+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (28063666+30233088*z)) :
    Q P (28063666+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28063666+30233088*z=28063666+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_6090 inv menu _ live below
  · have e : 28063666+30233088*z=58296754+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_12651 inv menu _ live below
  · have e : 28063666+30233088*z=88529842+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_19212 inv menu _ live below

theorem node2187_1716 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (7908274+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (7908274+10077696*z)) :
    Q P (7908274+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7908274+10077696*z=7908274+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_1716 inv menu _ live below
  · have e : 7908274+10077696*z=17985970+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3903 inv menu _ live below
  · have e : 7908274+10077696*z=28063666+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_6090 inv menu _ live below

theorem node729_258 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1189810+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1189810+3359232*z)) :
    Q P (1189810+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1189810+3359232*z=1189810+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_258 inv menu _ live below
  · have e : 1189810+3359232*z=4549042+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_987 inv menu _ live below
  · have e : 1189810+3359232*z=7908274+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1716 inv menu _ live below

theorem node6561_501 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2309554+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2309554+30233088*z)) :
    Q P (2309554+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2309554+30233088*z=2309554+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_501 inv menu _ live below
  · have e : 2309554+30233088*z=32542642+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_7062 inv menu _ live below
  · have e : 2309554+30233088*z=62775730+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_13623 inv menu _ live below

theorem node19683_2688 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (12387250+90699264*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (12387250+90699264*z)) :
    Q P (12387250+90699264*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12387250+90699264*z=12387250+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_2688 inv menu _ live below
  · have e : 12387250+90699264*z=103086514+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_22371 inv menu _ live below
  · have e : 12387250+90699264*z=193785778+272097792*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray59049_42054 inv menu _ live below

theorem node6561_2688 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (12387250+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (12387250+30233088*z)) :
    Q P (12387250+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 12387250+30233088*z=12387250+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact node19683_2688 inv menu _ live below
  · have e : 12387250+30233088*z=42620338+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_9249 inv menu _ live below
  · have e : 12387250+30233088*z=72853426+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_15810 inv menu _ live below

theorem node6561_4875 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (22464946+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (22464946+30233088*z)) :
    Q P (22464946+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 22464946+30233088*z=22464946+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_4875 inv menu _ live below
  · have e : 22464946+30233088*z=52698034+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_11436 inv menu _ live below
  · have e : 22464946+30233088*z=82931122+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_17997 inv menu _ live below

theorem node2187_501 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2309554+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2309554+10077696*z)) :
    Q P (2309554+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2309554+10077696*z=2309554+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_501 inv menu _ live below
  · have e : 2309554+10077696*z=12387250+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_2688 inv menu _ live below
  · have e : 2309554+10077696*z=22464946+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4875 inv menu _ live below

theorem node6561_4146 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (19105714+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (19105714+30233088*z)) :
    Q P (19105714+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 19105714+30233088*z=19105714+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_4146 inv menu _ live below
  · have e : 19105714+30233088*z=49338802+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10707 inv menu _ live below
  · have e : 19105714+30233088*z=79571890+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_17268 inv menu _ live below

theorem node6561_6333 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (29183410+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (29183410+30233088*z)) :
    Q P (29183410+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 29183410+30233088*z=29183410+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_6333 inv menu _ live below
  · have e : 29183410+30233088*z=59416498+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_12894 inv menu _ live below
  · have e : 29183410+30233088*z=89649586+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_19455 inv menu _ live below

theorem node2187_1959 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (9028018+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (9028018+10077696*z)) :
    Q P (9028018+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 9028018+10077696*z=9028018+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1959 inv menu _ live below
  · have e : 9028018+10077696*z=19105714+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_4146 inv menu _ live below
  · have e : 9028018+10077696*z=29183410+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_6333 inv menu _ live below

theorem node729_501 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2309554+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2309554+3359232*z)) :
    Q P (2309554+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2309554+3359232*z=2309554+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_501 inv menu _ live below
  · have e : 2309554+3359232*z=5668786+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1230 inv menu _ live below
  · have e : 2309554+3359232*z=9028018+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1959 inv menu _ live below

theorem node243_15 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (70066+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (70066+1119744*z)) :
    Q P (70066+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 70066+1119744*z=70066+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_15 inv menu _ live below
  · have e : 70066+1119744*z=1189810+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_258 inv menu _ live below
  · have e : 70066+1119744*z=2309554+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_501 inv menu _ live below

theorem node729_582 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (2682802+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (2682802+3359232*z)) :
    Q P (2682802+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 2682802+3359232*z=2682802+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_582 inv menu _ live below
  · have e : 2682802+3359232*z=6042034+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1311 inv menu _ live below
  · have e : 2682802+3359232*z=9401266+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_2040 inv menu _ live below

theorem node243_96 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (443314+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (443314+1119744*z)) :
    Q P (443314+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 443314+1119744*z=443314+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_96 inv menu _ live below
  · have e : 443314+1119744*z=1563058+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_339 inv menu _ live below
  · have e : 443314+1119744*z=2682802+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_582 inv menu _ live below

theorem node243_177 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (816562+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (816562+1119744*z)) :
    Q P (816562+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 816562+1119744*z=816562+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_177 inv menu _ live below
  · have e : 816562+1119744*z=1936306+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_420 inv menu _ live below
  · have e : 816562+1119744*z=3056050+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_663 inv menu _ live below

theorem node81_15 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (70066+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (70066+373248*z)) :
    Q P (70066+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 70066+373248*z=70066+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_15 inv menu _ live below
  · have e : 70066+373248*z=443314+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_96 inv menu _ live below
  · have e : 70066+373248*z=816562+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_177 inv menu _ live below

theorem node27_15 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (70066+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (70066+124416*z)) :
    Q P (70066+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 70066+124416*z=70066+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_15 inv menu _ live below
  · have e : 70066+124416*z=194482+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_42 inv menu _ live below
  · have e : 70066+124416*z=318898+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray81_69 inv menu _ live below

theorem node243_105 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (484786+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (484786+1119744*z)) :
    Q P (484786+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 484786+1119744*z=484786+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_105 inv menu _ live below
  · have e : 484786+1119744*z=1604530+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_348 inv menu _ live below
  · have e : 484786+1119744*z=2724274+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_591 inv menu _ live below

theorem node81_24 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (111538+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (111538+373248*z)) :
    Q P (111538+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 111538+373248*z=111538+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_24 inv menu _ live below
  · have e : 111538+373248*z=484786+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_105 inv menu _ live below
  · have e : 111538+373248*z=858034+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_186 inv menu _ live below

theorem node729_375 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (1728946+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (1728946+3359232*z)) :
    Q P (1728946+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 1728946+3359232*z=1728946+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_375 inv menu _ live below
  · have e : 1728946+3359232*z=5088178+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1104 inv menu _ live below
  · have e : 1728946+3359232*z=8447410+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_1833 inv menu _ live below

theorem node243_132 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (609202+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (609202+1119744*z)) :
    Q P (609202+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 609202+1119744*z=609202+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_132 inv menu _ live below
  · have e : 609202+1119744*z=1728946+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_375 inv menu _ live below
  · have e : 609202+1119744*z=2848690+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_618 inv menu _ live below

theorem node81_51 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (235954+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (235954+373248*z)) :
    Q P (235954+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 235954+373248*z=235954+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_51 inv menu _ live below
  · have e : 235954+373248*z=609202+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_132 inv menu _ live below
  · have e : 235954+373248*z=982450+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_213 inv menu _ live below

theorem node6561_3804 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (17529778+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (17529778+30233088*z)) :
    Q P (17529778+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 17529778+30233088*z=17529778+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_3804 inv menu _ live below
  · have e : 17529778+30233088*z=47762866+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_10365 inv menu _ live below
  · have e : 17529778+30233088*z=77995954+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_16926 inv menu _ live below

theorem node6561_5991 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (27607474+30233088*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (27607474+30233088*z)) :
    Q P (27607474+30233088*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 27607474+30233088*z=27607474+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_5991 inv menu _ live below
  · have e : 27607474+30233088*z=57840562+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_12552 inv menu _ live below
  · have e : 27607474+30233088*z=88073650+90699264*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray19683_19113 inv menu _ live below

theorem node2187_1617 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (7452082+10077696*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (7452082+10077696*z)) :
    Q P (7452082+10077696*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 7452082+10077696*z=7452082+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray6561_1617 inv menu _ live below
  · have e : 7452082+10077696*z=17529778+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_3804 inv menu _ live below
  · have e : 7452082+10077696*z=27607474+30233088*(z/3) := by omega
    rw [e] at live below ⊢
    exact node6561_5991 inv menu _ live below

theorem node729_159 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (733618+3359232*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (733618+3359232*z)) :
    Q P (733618+3359232*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 733618+3359232*z=733618+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_159 inv menu _ live below
  · have e : 733618+3359232*z=4092850+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray2187_888 inv menu _ live below
  · have e : 733618+3359232*z=7452082+10077696*(z/3) := by omega
    rw [e] at live below ⊢
    exact node2187_1617 inv menu _ live below

theorem node243_159 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (733618+1119744*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (733618+1119744*z)) :
    Q P (733618+1119744*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 733618+1119744*z=733618+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact node729_159 inv menu _ live below
  · have e : 733618+1119744*z=1853362+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_402 inv menu _ live below
  · have e : 733618+1119744*z=2973106+3359232*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray729_645 inv menu _ live below

theorem node81_78 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (360370+373248*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (360370+373248*z)) :
    Q P (360370+373248*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 360370+373248*z=360370+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_78 inv menu _ live below
  · have e : 360370+373248*z=733618+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact node243_159 inv menu _ live below
  · have e : 360370+373248*z=1106866+1119744*(z/3) := by omega
    rw [e] at live below ⊢
    exact ray243_240 inv menu _ live below

theorem node27_24 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (111538+124416*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (111538+124416*z)) :
    Q P (111538+124416*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 111538+124416*z=111538+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_24 inv menu _ live below
  · have e : 111538+124416*z=235954+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_51 inv menu _ live below
  · have e : 111538+124416*z=360370+373248*(z/3) := by omega
    rw [e] at live below ⊢
    exact node81_78 inv menu _ live below

theorem node9_6 {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (menu : Menu S A X G L P) (z : ℕ)
    (live : Live (28594+41472*z)) (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X G L) P (28594+41472*z)) :
    Q P (28594+41472*z) := by
  have residues : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases residues with s|s|s
  · have e : 28594+41472*z=28594+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_6 inv menu _ live below
  · have e : 28594+41472*z=70066+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_15 inv menu _ live below
  · have e : 28594+41472*z=111538+124416*(z/3) := by omega
    rw [e] at live below ⊢
    exact node27_24 inv menu _ live below

end CollatzConjecture.Row314RebookCompSix
