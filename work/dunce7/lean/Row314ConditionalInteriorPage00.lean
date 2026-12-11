import Collatz.Community.Ledger.Row314ConditionalInteriorCore

namespace CollatzConjecture.Row314ConditionalInterior
open Row314JointInterior
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314JointPrice (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

theorem ray4608_1202 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (346258+1327104*t)) (live : Live (346258+1327104*t)) (below : TriplingAgreementBelowWith W P (346258+1327104*t)) :
    Q P (346258+1327104*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=42) (j:=96) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 346258+1327104*t=3000466+1327104*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨3000466,1327104⟩) (clock:=14) (rs:=b4608_1202) .b4608_1202Path .p4608_1202 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray4608_2738 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (788626+1327104*t)) (live : Live (788626+1327104*t)) (below : TriplingAgreementBelowWith W P (788626+1327104*t)) :
    Q P (788626+1327104*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=53) (j:=61) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=64) (j:=72) (by decide +kernel)
  have eq : 788626+1327104*t=3442834+1327104*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨3442834,1327104⟩) (clock:=14) (rs:=b4608_2738) .b4608_2738Path .p4608_2738 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray13824_178 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (51346+3981312*t)) (live : Live (51346+3981312*t)) (below : TriplingAgreementBelowWith W P (51346+3981312*t)) :
    Q P (51346+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 51346+3981312*t=4032658+3981312*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨4032658,3981312⟩) (clock:=14) (rs:=b13824_178) .b13824_178Path .p13824_178 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray13824_10930 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (3147922+3981312*t)) (live : Live (3147922+3981312*t)) (below : TriplingAgreementBelowWith W P (3147922+3981312*t)) :
    Q P (3147922+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=63) (j:=47) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 3147922+3981312*t=11110546+3981312*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨11110546,3981312⟩) (clock:=14) (rs:=b13824_10930) .b13824_10930Path .p13824_10930 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray13824_12466 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (3590290+3981312*t)) (live : Live (3590290+3981312*t)) (below : TriplingAgreementBelowWith W P (3590290+3981312*t)) :
    Q P (3590290+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  have eq : 3590290+3981312*t=11552914+3981312*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨11552914,3981312⟩) (clock:=14) (rs:=b13824_12466) .b13824_12466Path .p13824_12466 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray13824_11442 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (3295378+3981312*t)) (live : Live (3295378+3981312*t)) (below : TriplingAgreementBelowWith W P (3295378+3981312*t)) :
    Q P (3295378+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=99) (j:=126) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eq : 3295378+3981312*t=11258002+3981312*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨11258002,3981312⟩) (clock:=14) (rs:=b13824_11442) .b13824_11442Path .p13824_11442 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray13824_12978 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (3737746+3981312*t)) (live : Live (3737746+3981312*t)) (below : TriplingAgreementBelowWith W P (3737746+3981312*t)) :
    Q P (3737746+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 3737746+3981312*t=11700370+3981312*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨11700370,3981312⟩) (clock:=14) (rs:=b13824_12978) .b13824_12978Path .p13824_12978 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray13824_4274 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (1230994+3981312*t)) (live : Live (1230994+3981312*t)) (below : TriplingAgreementBelowWith W P (1230994+3981312*t)) :
    Q P (1230994+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=27) (j:=27) (by decide +kernel)
  have eq : 1230994+3981312*t=9193618+3981312*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨9193618,3981312⟩) (clock:=14) (rs:=b13824_4274) .b13824_4274Path .p13824_4274 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray13824_8882 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (2558098+3981312*t)) (live : Live (2558098+3981312*t)) (below : TriplingAgreementBelowWith W P (2558098+3981312*t)) :
    Q P (2558098+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 2558098+3981312*t=10520722+3981312*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨10520722,3981312⟩) (clock:=14) (rs:=b13824_8882) .b13824_8882Path .p13824_8882 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_18610 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (5359762+11943936*t)) (live : Live (5359762+11943936*t)) (below : TriplingAgreementBelowWith W P (5359762+11943936*t)) :
    Q P (5359762+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=61) (j:=107) (by decide +kernel)
  have eq : 5359762+11943936*t=29247634+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨29247634,11943936⟩) (clock:=14) (rs:=b41472_18610) .b41472_18610Path .p41472_18610 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_9394 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (2705554+11943936*t)) (live : Live (2705554+11943936*t)) (below : TriplingAgreementBelowWith W P (2705554+11943936*t)) :
    Q P (2705554+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=144) (j:=87) (by decide +kernel)
  have eq : 2705554+11943936*t=14649490+11943936*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨14649490,11943936⟩) (clock:=14) (rs:=b41472_9394) .b41472_9394Path .p41472_9394 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray41472_23218 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (6686866+11943936*t)) (live : Live (6686866+11943936*t)) (below : TriplingAgreementBelowWith W P (6686866+11943936*t)) :
    Q P (6686866+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=120) (j:=104) (by decide +kernel)
  have eq : 6686866+11943936*t=18630802+11943936*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨18630802,11943936⟩) (clock:=14) (rs:=b41472_23218) .b41472_23218Path .p41472_23218 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray41472_37042 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (10668178+11943936*t)) (live : Live (10668178+11943936*t)) (below : TriplingAgreementBelowWith W P (10668178+11943936*t)) :
    Q P (10668178+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 10668178+11943936*t=22612114+11943936*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨22612114,11943936⟩) (clock:=14) (rs:=b41472_37042) .b41472_37042Path .p41472_37042 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray41472_1714 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (493714+11943936*t)) (live : Live (493714+11943936*t)) (below : TriplingAgreementBelowWith W P (493714+11943936*t)) :
    Q P (493714+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 493714+11943936*t=24381586+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨24381586,11943936⟩) (clock:=14) (rs:=b41472_1714) .b41472_1714Path .p41472_1714 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_15538 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (4475026+11943936*t)) (live : Live (4475026+11943936*t)) (below : TriplingAgreementBelowWith W P (4475026+11943936*t)) :
    Q P (4475026+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=75) (j:=113) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=107) (j:=126) (by decide +kernel)
  have eq : 4475026+11943936*t=28362898+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨28362898,11943936⟩) (clock:=14) (rs:=b41472_15538) .b41472_15538Path .p41472_15538 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_17074 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (4917394+11943936*t)) (live : Live (4917394+11943936*t)) (below : TriplingAgreementBelowWith W P (4917394+11943936*t)) :
    Q P (4917394+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=69) (j:=99) (by decide +kernel)
  have eq : 4917394+11943936*t=28805266+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨28805266,11943936⟩) (clock:=14) (rs:=b41472_17074) .b41472_17074Path .p41472_17074 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_7858 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (2263186+11943936*t)) (live : Live (2263186+11943936*t)) (below : TriplingAgreementBelowWith W P (2263186+11943936*t)) :
    Q P (2263186+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=85) (j:=55) (by decide +kernel)
  have eq : 2263186+11943936*t=14207122+11943936*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨14207122,11943936⟩) (clock:=14) (rs:=b41472_7858) .b41472_7858Path .p41472_7858 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray41472_21682 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (6244498+11943936*t)) (live : Live (6244498+11943936*t)) (below : TriplingAgreementBelowWith W P (6244498+11943936*t)) :
    Q P (6244498+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=47) (j:=47) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=30) (j:=30) (by decide +kernel)
  have eq : 6244498+11943936*t=30132370+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨30132370,11943936⟩) (clock:=14) (rs:=b41472_21682) .b41472_21682Path .p41472_21682 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_35506 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (10225810+11943936*t)) (live : Live (10225810+11943936*t)) (below : TriplingAgreementBelowWith W P (10225810+11943936*t)) :
    Q P (10225810+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=64) (j:=64) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=140) (j:=48) (by decide +kernel)
  have eq : 10225810+11943936*t=34113682+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨34113682,11943936⟩) (clock:=14) (rs:=b41472_35506) .b41472_35506Path .p41472_35506 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_28338 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (8161426+11943936*t)) (live : Live (8161426+11943936*t)) (below : TriplingAgreementBelowWith W P (8161426+11943936*t)) :
    Q P (8161426+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 8161426+11943936*t=32049298+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨32049298,11943936⟩) (clock:=14) (rs:=b41472_28338) .b41472_28338Path .p41472_28338 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_16050 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (4622482+11943936*t)) (live : Live (4622482+11943936*t)) (below : TriplingAgreementBelowWith W P (4622482+11943936*t)) :
    Q P (4622482+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=102) (j:=94) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 4622482+11943936*t=28510354+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨28510354,11943936⟩) (clock:=14) (rs:=b41472_16050) .b41472_16050Path .p41472_16050 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_29874 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (8603794+11943936*t)) (live : Live (8603794+11943936*t)) (below : TriplingAgreementBelowWith W P (8603794+11943936*t)) :
    Q P (8603794+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=73) (j:=54) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 8603794+11943936*t=32491666+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨32491666,11943936⟩) (clock:=14) (rs:=b41472_29874) .b41472_29874Path .p41472_29874 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_6834 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (1968274+11943936*t)) (live : Live (1968274+11943936*t)) (below : TriplingAgreementBelowWith W P (1968274+11943936*t)) :
    Q P (1968274+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=42) (j:=42) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=64) (j:=132) (by decide +kernel)
  have eq : 1968274+11943936*t=25856146+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨25856146,11943936⟩) (clock:=14) (rs:=b41472_6834) .b41472_6834Path .p41472_6834 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_3762 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (1083538+11943936*t)) (live : Live (1083538+11943936*t)) (below : TriplingAgreementBelowWith W P (1083538+11943936*t)) :
    Q P (1083538+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 1083538+11943936*t=24971410+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨24971410,11943936⟩) (clock:=14) (rs:=b41472_3762) .b41472_3762Path .p41472_3762 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_17586 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (5064850+11943936*t)) (live : Live (5064850+11943936*t)) (below : TriplingAgreementBelowWith W P (5064850+11943936*t)) :
    Q P (5064850+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=23) (j:=23) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=22) (j:=22) (by decide +kernel)
  have eq : 5064850+11943936*t=28952722+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨28952722,11943936⟩) (clock:=14) (rs:=b41472_17586) .b41472_17586Path .p41472_17586 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_22194 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (6391954+11943936*t)) (live : Live (6391954+11943936*t)) (below : TriplingAgreementBelowWith W P (6391954+11943936*t)) :
    Q P (6391954+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 6391954+11943936*t=18335890+11943936*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨18335890,11943936⟩) (clock:=14) (rs:=b41472_22194) .b41472_22194Path .p41472_22194 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray41472_13490 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (3885202+11943936*t)) (live : Live (3885202+11943936*t)) (below : TriplingAgreementBelowWith W P (3885202+11943936*t)) :
    Q P (3885202+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=181) (j:=135) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 3885202+11943936*t=27773074+11943936*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨27773074,11943936⟩) (clock:=14) (rs:=b41472_13490) .b41472_13490Path .p41472_13490 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray41472_41138 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (11847826+11943936*t)) (live : Live (11847826+11943936*t)) (below : TriplingAgreementBelowWith W P (11847826+11943936*t)) :
    Q P (11847826+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 11847826+11943936*t=23791762+11943936*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨23791762,11943936⟩) (clock:=14) (rs:=b41472_41138) .b41472_41138Path .p41472_41138 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray124416_46258 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (13322386+35831808*t)) (live : Live (13322386+35831808*t)) (below : TriplingAgreementBelowWith W P (13322386+35831808*t)) :
    Q P (13322386+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=114) (j:=68) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=95) (j:=65) (by decide +kernel)
  have eq : 13322386+35831808*t=84986002+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨84986002,35831808⟩) (clock:=14) (rs:=b124416_46258) .b124416_46258Path .p124416_46258 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_73906 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (21285010+35831808*t)) (live : Live (21285010+35831808*t)) (below : TriplingAgreementBelowWith W P (21285010+35831808*t)) :
    Q P (21285010+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have eq : 21285010+35831808*t=92948626+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨92948626,35831808⟩) (clock:=14) (rs:=b124416_73906) .b124416_73906Path .p124416_73906 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_115378 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (33228946+35831808*t)) (live : Live (33228946+35831808*t)) (below : TriplingAgreementBelowWith W P (33228946+35831808*t)) :
    Q P (33228946+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 33228946+35831808*t=104892562+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨104892562,35831808⟩) (clock:=14) (rs:=b124416_115378) .b124416_115378Path .p124416_115378 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_6322 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (1820818+35831808*t)) (live : Live (1820818+35831808*t)) (below : TriplingAgreementBelowWith W P (1820818+35831808*t)) :
    Q P (1820818+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=70) (j:=70) (by decide +kernel)
  have eq : 1820818+35831808*t=73484434+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨73484434,35831808⟩) (clock:=14) (rs:=b124416_6322) .b124416_6322Path .p124416_6322 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_89266 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (25708690+35831808*t)) (live : Live (25708690+35831808*t)) (below : TriplingAgreementBelowWith W P (25708690+35831808*t)) :
    Q P (25708690+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=83) (j:=91) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eq : 25708690+35831808*t=97372306+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨97372306,35831808⟩) (clock:=14) (rs:=b124416_89266) .b124416_89266Path .p124416_89266 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_20146 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (5802130+35831808*t)) (live : Live (5802130+35831808*t)) (below : TriplingAgreementBelowWith W P (5802130+35831808*t)) :
    Q P (5802130+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  have eq : 5802130+35831808*t=41633938+35831808*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨41633938,35831808⟩) (clock:=14) (rs:=b124416_20146) .b124416_20146Path .p124416_20146 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray124416_103090 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (29690002+35831808*t)) (live : Live (29690002+35831808*t)) (below : TriplingAgreementBelowWith W P (29690002+35831808*t)) :
    Q P (29690002+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 29690002+35831808*t=101353618+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨101353618,35831808⟩) (clock:=14) (rs:=b124416_103090) .b124416_103090Path .p124416_103090 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_33970 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (9783442+35831808*t)) (live : Live (9783442+35831808*t)) (below : TriplingAgreementBelowWith W P (9783442+35831808*t)) :
    Q P (9783442+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=92) (j:=130) (by decide +kernel)
  have eq : 9783442+35831808*t=45615250+35831808*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨45615250,35831808⟩) (clock:=14) (rs:=b124416_33970) .b124416_33970Path .p124416_33970 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray124416_44722 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (12880018+35831808*t)) (live : Live (12880018+35831808*t)) (below : TriplingAgreementBelowWith W P (12880018+35831808*t)) :
    Q P (12880018+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=145) (j:=107) (by decide +kernel)
  have eq : 12880018+35831808*t=84543634+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨84543634,35831808⟩) (clock:=14) (rs:=b124416_44722) .b124416_44722Path .p124416_44722 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_86194 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (24823954+35831808*t)) (live : Live (24823954+35831808*t)) (below : TriplingAgreementBelowWith W P (24823954+35831808*t)) :
    Q P (24823954+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=97) (j:=70) (by decide +kernel)
  have eq : 24823954+35831808*t=96487570+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨96487570,35831808⟩) (clock:=14) (rs:=b124416_86194) .b124416_86194Path .p124416_86194 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_113842 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (32786578+35831808*t)) (live : Live (32786578+35831808*t)) (below : TriplingAgreementBelowWith W P (32786578+35831808*t)) :
    Q P (32786578+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=38) (j:=38) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eq : 32786578+35831808*t=104450194+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨104450194,35831808⟩) (clock:=14) (rs:=b124416_113842) .b124416_113842Path .p124416_113842 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_42162 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (12142738+35831808*t)) (live : Live (12142738+35831808*t)) (below : TriplingAgreementBelowWith W P (12142738+35831808*t)) :
    Q P (12142738+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=131) (j:=58) (by decide +kernel)
  have eq : 12142738+35831808*t=83806354+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨83806354,35831808⟩) (clock:=14) (rs:=b124416_42162) .b124416_42162Path .p124416_42162 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_60594 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (17451154+35831808*t)) (live : Live (17451154+35831808*t)) (below : TriplingAgreementBelowWith W P (17451154+35831808*t)) :
    Q P (17451154+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=96) (j:=126) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eq : 17451154+35831808*t=89114770+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨89114770,35831808⟩) (clock:=14) (rs:=b124416_60594) .b124416_60594Path .p124416_60594 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_32946 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (9488530+35831808*t)) (live : Live (9488530+35831808*t)) (below : TriplingAgreementBelowWith W P (9488530+35831808*t)) :
    Q P (9488530+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  have eq : 9488530+35831808*t=81152146+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨81152146,35831808⟩) (clock:=14) (rs:=b124416_32946) .b124416_32946Path .p124416_32946 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_9906 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (2853010+35831808*t)) (live : Live (2853010+35831808*t)) (below : TriplingAgreementBelowWith W P (2853010+35831808*t)) :
    Q P (2853010+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=151) (j:=124) (by decide +kernel)
  have eq : 2853010+35831808*t=74516626+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨74516626,35831808⟩) (clock:=14) (rs:=b124416_9906) .b124416_9906Path .p124416_9906 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_51378 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (14796946+35831808*t)) (live : Live (14796946+35831808*t)) (below : TriplingAgreementBelowWith W P (14796946+35831808*t)) :
    Q P (14796946+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  have eq : 14796946+35831808*t=86460562+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨86460562,35831808⟩) (clock:=14) (rs:=b124416_51378) .b124416_51378Path .p124416_51378 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_23730 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (6834322+35831808*t)) (live : Live (6834322+35831808*t)) (below : TriplingAgreementBelowWith W P (6834322+35831808*t)) :
    Q P (6834322+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=104) (j:=58) (by decide +kernel)
  have eq : 6834322+35831808*t=42666130+35831808*(t-1) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨42666130,35831808⟩) (clock:=14) (rs:=b124416_23730) .b124416_23730Path .p124416_23730 (by decide +kernel) (by decide +kernel) (t-1) on live below

theorem ray124416_65202 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (18778258+35831808*t)) (live : Live (18778258+35831808*t)) (below : TriplingAgreementBelowWith W P (18778258+35831808*t)) :
    Q P (18778258+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=69) (j:=66) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=56) (j:=145) (by decide +kernel)
  have eq : 18778258+35831808*t=90441874+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨90441874,35831808⟩) (clock:=14) (rs:=b124416_65202) .b124416_65202Path .p124416_65202 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_106674 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (30722194+35831808*t)) (live : Live (30722194+35831808*t)) (below : TriplingAgreementBelowWith W P (30722194+35831808*t)) :
    Q P (30722194+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have eq : 30722194+35831808*t=102385810+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨102385810,35831808⟩) (clock:=14) (rs:=b124416_106674) .b124416_106674Path .p124416_106674 (by decide +kernel) (by decide +kernel) (t-2) on live below

theorem ray124416_37554 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (on : S (10815634+35831808*t)) (live : Live (10815634+35831808*t)) (below : TriplingAgreementBelowWith W P (10815634+35831808*t)) :
    Q P (10815634+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 10815634+35831808*t=82479250+35831808*(t-2) := by omega
  rw [eq] at on live below ⊢
  exact leaf menu inv (f:=⟨82479250,35831808⟩) (clock:=14) (rs:=b124416_37554) .b124416_37554Path .p124416_37554 (by decide +kernel) (by decide +kernel) (t-2) on live below

end CollatzConjecture.Row314ConditionalInterior
