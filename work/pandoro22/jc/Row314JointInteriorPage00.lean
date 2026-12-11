import Collatz.Community.Ledger.Row314JointInteriorCore

namespace CollatzConjecture.Row314JointInterior
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314JointPrice (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

theorem ray4608_1202 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (346258+1327104*t)) (below : TriplingAgreementBelowWith (weight E G L) P (346258+1327104*t)) :
    Q P (346258+1327104*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=42) (j:=96) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 346258+1327104*t=3000466+1327104*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨3000466,1327104⟩) (clock:=14) (rs:=b4608_1202) .b4608_1202Path (by decide +kernel) (t-2) live below

theorem ray4608_2738 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (788626+1327104*t)) (below : TriplingAgreementBelowWith (weight E G L) P (788626+1327104*t)) :
    Q P (788626+1327104*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=53) (j:=61) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=64) (j:=72) (by decide +kernel)
  have eq : 788626+1327104*t=3442834+1327104*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨3442834,1327104⟩) (clock:=14) (rs:=b4608_2738) .b4608_2738Path (by decide +kernel) (t-2) live below

theorem ray13824_178 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (51346+3981312*t)) (below : TriplingAgreementBelowWith (weight E G L) P (51346+3981312*t)) :
    Q P (51346+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 51346+3981312*t=4032658+3981312*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨4032658,3981312⟩) (clock:=14) (rs:=b13824_178) .b13824_178Path (by decide +kernel) (t-1) live below

theorem ray13824_10930 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (3147922+3981312*t)) (below : TriplingAgreementBelowWith (weight E G L) P (3147922+3981312*t)) :
    Q P (3147922+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=63) (j:=47) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 3147922+3981312*t=11110546+3981312*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨11110546,3981312⟩) (clock:=14) (rs:=b13824_10930) .b13824_10930Path (by decide +kernel) (t-2) live below

theorem ray13824_12466 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (3590290+3981312*t)) (below : TriplingAgreementBelowWith (weight E G L) P (3590290+3981312*t)) :
    Q P (3590290+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  have eq : 3590290+3981312*t=11552914+3981312*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨11552914,3981312⟩) (clock:=14) (rs:=b13824_12466) .b13824_12466Path (by decide +kernel) (t-2) live below

theorem ray13824_11442 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (3295378+3981312*t)) (below : TriplingAgreementBelowWith (weight E G L) P (3295378+3981312*t)) :
    Q P (3295378+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=99) (j:=126) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eq : 3295378+3981312*t=11258002+3981312*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨11258002,3981312⟩) (clock:=14) (rs:=b13824_11442) .b13824_11442Path (by decide +kernel) (t-2) live below

theorem ray13824_12978 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (3737746+3981312*t)) (below : TriplingAgreementBelowWith (weight E G L) P (3737746+3981312*t)) :
    Q P (3737746+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 3737746+3981312*t=11700370+3981312*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨11700370,3981312⟩) (clock:=14) (rs:=b13824_12978) .b13824_12978Path (by decide +kernel) (t-2) live below

theorem ray13824_4274 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (1230994+3981312*t)) (below : TriplingAgreementBelowWith (weight E G L) P (1230994+3981312*t)) :
    Q P (1230994+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=27) (j:=27) (by decide +kernel)
  have eq : 1230994+3981312*t=9193618+3981312*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨9193618,3981312⟩) (clock:=14) (rs:=b13824_4274) .b13824_4274Path (by decide +kernel) (t-2) live below

theorem ray13824_8882 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (2558098+3981312*t)) (below : TriplingAgreementBelowWith (weight E G L) P (2558098+3981312*t)) :
    Q P (2558098+3981312*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 2558098+3981312*t=10520722+3981312*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨10520722,3981312⟩) (clock:=14) (rs:=b13824_8882) .b13824_8882Path (by decide +kernel) (t-2) live below

theorem ray41472_18610 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (5359762+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (5359762+11943936*t)) :
    Q P (5359762+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=61) (j:=107) (by decide +kernel)
  have eq : 5359762+11943936*t=29247634+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨29247634,11943936⟩) (clock:=14) (rs:=b41472_18610) .b41472_18610Path (by decide +kernel) (t-2) live below

theorem ray41472_9394 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (2705554+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (2705554+11943936*t)) :
    Q P (2705554+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=144) (j:=87) (by decide +kernel)
  have eq : 2705554+11943936*t=14649490+11943936*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨14649490,11943936⟩) (clock:=14) (rs:=b41472_9394) .b41472_9394Path (by decide +kernel) (t-1) live below

theorem ray41472_23218 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (6686866+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (6686866+11943936*t)) :
    Q P (6686866+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=120) (j:=104) (by decide +kernel)
  have eq : 6686866+11943936*t=18630802+11943936*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨18630802,11943936⟩) (clock:=14) (rs:=b41472_23218) .b41472_23218Path (by decide +kernel) (t-1) live below

theorem ray41472_37042 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (10668178+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (10668178+11943936*t)) :
    Q P (10668178+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 10668178+11943936*t=22612114+11943936*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨22612114,11943936⟩) (clock:=14) (rs:=b41472_37042) .b41472_37042Path (by decide +kernel) (t-1) live below

theorem ray41472_1714 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (493714+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (493714+11943936*t)) :
    Q P (493714+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 493714+11943936*t=24381586+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨24381586,11943936⟩) (clock:=14) (rs:=b41472_1714) .b41472_1714Path (by decide +kernel) (t-2) live below

theorem ray41472_15538 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (4475026+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (4475026+11943936*t)) :
    Q P (4475026+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=75) (j:=113) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=107) (j:=126) (by decide +kernel)
  have eq : 4475026+11943936*t=28362898+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨28362898,11943936⟩) (clock:=14) (rs:=b41472_15538) .b41472_15538Path (by decide +kernel) (t-2) live below

theorem ray41472_17074 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (4917394+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (4917394+11943936*t)) :
    Q P (4917394+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=69) (j:=99) (by decide +kernel)
  have eq : 4917394+11943936*t=28805266+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨28805266,11943936⟩) (clock:=14) (rs:=b41472_17074) .b41472_17074Path (by decide +kernel) (t-2) live below

theorem ray41472_7858 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (2263186+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (2263186+11943936*t)) :
    Q P (2263186+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=85) (j:=55) (by decide +kernel)
  have eq : 2263186+11943936*t=14207122+11943936*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨14207122,11943936⟩) (clock:=14) (rs:=b41472_7858) .b41472_7858Path (by decide +kernel) (t-1) live below

theorem ray41472_21682 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (6244498+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (6244498+11943936*t)) :
    Q P (6244498+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=47) (j:=47) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=30) (j:=30) (by decide +kernel)
  have eq : 6244498+11943936*t=30132370+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨30132370,11943936⟩) (clock:=14) (rs:=b41472_21682) .b41472_21682Path (by decide +kernel) (t-2) live below

theorem ray41472_35506 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (10225810+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (10225810+11943936*t)) :
    Q P (10225810+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=64) (j:=64) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=140) (j:=48) (by decide +kernel)
  have eq : 10225810+11943936*t=34113682+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨34113682,11943936⟩) (clock:=14) (rs:=b41472_35506) .b41472_35506Path (by decide +kernel) (t-2) live below

theorem ray41472_28338 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (8161426+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (8161426+11943936*t)) :
    Q P (8161426+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 8161426+11943936*t=32049298+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨32049298,11943936⟩) (clock:=14) (rs:=b41472_28338) .b41472_28338Path (by decide +kernel) (t-2) live below

theorem ray41472_16050 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (4622482+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (4622482+11943936*t)) :
    Q P (4622482+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=102) (j:=94) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 4622482+11943936*t=28510354+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨28510354,11943936⟩) (clock:=14) (rs:=b41472_16050) .b41472_16050Path (by decide +kernel) (t-2) live below

theorem ray41472_29874 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (8603794+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (8603794+11943936*t)) :
    Q P (8603794+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=73) (j:=54) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 8603794+11943936*t=32491666+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨32491666,11943936⟩) (clock:=14) (rs:=b41472_29874) .b41472_29874Path (by decide +kernel) (t-2) live below

theorem ray41472_6834 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (1968274+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (1968274+11943936*t)) :
    Q P (1968274+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=42) (j:=42) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=64) (j:=132) (by decide +kernel)
  have eq : 1968274+11943936*t=25856146+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨25856146,11943936⟩) (clock:=14) (rs:=b41472_6834) .b41472_6834Path (by decide +kernel) (t-2) live below

theorem ray41472_3762 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (1083538+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (1083538+11943936*t)) :
    Q P (1083538+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 1083538+11943936*t=24971410+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨24971410,11943936⟩) (clock:=14) (rs:=b41472_3762) .b41472_3762Path (by decide +kernel) (t-2) live below

theorem ray41472_17586 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (5064850+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (5064850+11943936*t)) :
    Q P (5064850+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=23) (j:=23) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=22) (j:=22) (by decide +kernel)
  have eq : 5064850+11943936*t=28952722+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨28952722,11943936⟩) (clock:=14) (rs:=b41472_17586) .b41472_17586Path (by decide +kernel) (t-2) live below

theorem ray41472_22194 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (6391954+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (6391954+11943936*t)) :
    Q P (6391954+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 6391954+11943936*t=18335890+11943936*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨18335890,11943936⟩) (clock:=14) (rs:=b41472_22194) .b41472_22194Path (by decide +kernel) (t-1) live below

theorem ray41472_13490 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (3885202+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (3885202+11943936*t)) :
    Q P (3885202+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=181) (j:=135) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=19) (j:=19) (by decide +kernel)
  have eq : 3885202+11943936*t=27773074+11943936*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨27773074,11943936⟩) (clock:=14) (rs:=b41472_13490) .b41472_13490Path (by decide +kernel) (t-2) live below

theorem ray41472_41138 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (11847826+11943936*t)) (below : TriplingAgreementBelowWith (weight E G L) P (11847826+11943936*t)) :
    Q P (11847826+11943936*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 11847826+11943936*t=23791762+11943936*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨23791762,11943936⟩) (clock:=14) (rs:=b41472_41138) .b41472_41138Path (by decide +kernel) (t-1) live below

theorem ray124416_46258 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (13322386+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (13322386+35831808*t)) :
    Q P (13322386+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=114) (j:=68) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=95) (j:=65) (by decide +kernel)
  have eq : 13322386+35831808*t=84986002+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨84986002,35831808⟩) (clock:=14) (rs:=b124416_46258) .b124416_46258Path (by decide +kernel) (t-2) live below

theorem ray124416_73906 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (21285010+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (21285010+35831808*t)) :
    Q P (21285010+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have eq : 21285010+35831808*t=92948626+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨92948626,35831808⟩) (clock:=14) (rs:=b124416_73906) .b124416_73906Path (by decide +kernel) (t-2) live below

theorem ray124416_115378 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (33228946+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (33228946+35831808*t)) :
    Q P (33228946+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 33228946+35831808*t=104892562+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨104892562,35831808⟩) (clock:=14) (rs:=b124416_115378) .b124416_115378Path (by decide +kernel) (t-2) live below

theorem ray124416_6322 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (1820818+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (1820818+35831808*t)) :
    Q P (1820818+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=70) (j:=70) (by decide +kernel)
  have eq : 1820818+35831808*t=73484434+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨73484434,35831808⟩) (clock:=14) (rs:=b124416_6322) .b124416_6322Path (by decide +kernel) (t-2) live below

theorem ray124416_89266 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (25708690+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (25708690+35831808*t)) :
    Q P (25708690+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=83) (j:=91) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eq : 25708690+35831808*t=97372306+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨97372306,35831808⟩) (clock:=14) (rs:=b124416_89266) .b124416_89266Path (by decide +kernel) (t-2) live below

theorem ray124416_20146 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (5802130+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (5802130+35831808*t)) :
    Q P (5802130+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  have eq : 5802130+35831808*t=41633938+35831808*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨41633938,35831808⟩) (clock:=14) (rs:=b124416_20146) .b124416_20146Path (by decide +kernel) (t-1) live below

theorem ray124416_103090 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (29690002+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (29690002+35831808*t)) :
    Q P (29690002+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 29690002+35831808*t=101353618+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨101353618,35831808⟩) (clock:=14) (rs:=b124416_103090) .b124416_103090Path (by decide +kernel) (t-2) live below

theorem ray124416_33970 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (9783442+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (9783442+35831808*t)) :
    Q P (9783442+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=92) (j:=130) (by decide +kernel)
  have eq : 9783442+35831808*t=45615250+35831808*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨45615250,35831808⟩) (clock:=14) (rs:=b124416_33970) .b124416_33970Path (by decide +kernel) (t-1) live below

theorem ray124416_44722 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (12880018+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (12880018+35831808*t)) :
    Q P (12880018+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=145) (j:=107) (by decide +kernel)
  have eq : 12880018+35831808*t=84543634+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨84543634,35831808⟩) (clock:=14) (rs:=b124416_44722) .b124416_44722Path (by decide +kernel) (t-2) live below

theorem ray124416_86194 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (24823954+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (24823954+35831808*t)) :
    Q P (24823954+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=97) (j:=70) (by decide +kernel)
  have eq : 24823954+35831808*t=96487570+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨96487570,35831808⟩) (clock:=14) (rs:=b124416_86194) .b124416_86194Path (by decide +kernel) (t-2) live below

theorem ray124416_113842 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (32786578+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (32786578+35831808*t)) :
    Q P (32786578+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=38) (j:=38) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eq : 32786578+35831808*t=104450194+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨104450194,35831808⟩) (clock:=14) (rs:=b124416_113842) .b124416_113842Path (by decide +kernel) (t-2) live below

theorem ray124416_42162 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (12142738+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (12142738+35831808*t)) :
    Q P (12142738+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=131) (j:=58) (by decide +kernel)
  have eq : 12142738+35831808*t=83806354+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨83806354,35831808⟩) (clock:=14) (rs:=b124416_42162) .b124416_42162Path (by decide +kernel) (t-2) live below

theorem ray124416_60594 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (17451154+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (17451154+35831808*t)) :
    Q P (17451154+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=96) (j:=126) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  have eq : 17451154+35831808*t=89114770+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨89114770,35831808⟩) (clock:=14) (rs:=b124416_60594) .b124416_60594Path (by decide +kernel) (t-2) live below

theorem ray124416_32946 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (9488530+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (9488530+35831808*t)) :
    Q P (9488530+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=24) (j:=24) (by decide +kernel)
  have eq : 9488530+35831808*t=81152146+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨81152146,35831808⟩) (clock:=14) (rs:=b124416_32946) .b124416_32946Path (by decide +kernel) (t-2) live below

theorem ray124416_9906 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (2853010+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (2853010+35831808*t)) :
    Q P (2853010+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=21) (j:=21) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=151) (j:=124) (by decide +kernel)
  have eq : 2853010+35831808*t=74516626+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨74516626,35831808⟩) (clock:=14) (rs:=b124416_9906) .b124416_9906Path (by decide +kernel) (t-2) live below

theorem ray124416_51378 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (14796946+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (14796946+35831808*t)) :
    Q P (14796946+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=18) (j:=18) (by decide +kernel)
  have eq : 14796946+35831808*t=86460562+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨86460562,35831808⟩) (clock:=14) (rs:=b124416_51378) .b124416_51378Path (by decide +kernel) (t-2) live below

theorem ray124416_23730 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (6834322+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (6834322+35831808*t)) :
    Q P (6834322+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=104) (j:=58) (by decide +kernel)
  have eq : 6834322+35831808*t=42666130+35831808*(t-1) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨42666130,35831808⟩) (clock:=14) (rs:=b124416_23730) .b124416_23730Path (by decide +kernel) (t-1) live below

theorem ray124416_65202 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (18778258+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (18778258+35831808*t)) :
    Q P (18778258+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=69) (j:=66) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=56) (j:=145) (by decide +kernel)
  have eq : 18778258+35831808*t=90441874+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨90441874,35831808⟩) (clock:=14) (rs:=b124416_65202) .b124416_65202Path (by decide +kernel) (t-2) live below

theorem ray124416_106674 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (30722194+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (30722194+35831808*t)) :
    Q P (30722194+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=20) (j:=20) (by decide +kernel)
  have eq : 30722194+35831808*t=102385810+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨102385810,35831808⟩) (clock:=14) (rs:=b124416_106674) .b124416_106674Path (by decide +kernel) (t-2) live below

theorem ray124416_37554 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (t : ℕ)
    (live : Live (10815634+35831808*t)) (below : TriplingAgreementBelowWith (weight E G L) P (10815634+35831808*t)) :
    Q P (10815634+35831808*t) := by
  by_cases base0 : t=0
  · subst t
    exact meet inv (i:=17) (j:=17) (by decide +kernel)
  by_cases base1 : t=1
  · subst t
    exact meet inv (i:=16) (j:=16) (by decide +kernel)
  have eq : 10815634+35831808*t=82479250+35831808*(t-2) := by omega
  rw [eq] at live below ⊢
  exact leaf includeD inv (f:=⟨82479250,35831808⟩) (clock:=14) (rs:=b124416_37554) .b124416_37554Path (by decide +kernel) (t-2) live below

end CollatzConjecture.Row314JointInterior
