import Collatz.Community.Ledger.Row314JointInteriorPage00
import Collatz.Community.Ledger.Row314JointInteriorPage01

namespace CollatzConjecture.Row314JointInterior
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314JointPrice (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

def Part0 (h : ℕ) : Prop := h%4608=1202 ∨ h%4608=2738 ∨ h%13824=178 ∨ h%13824=10930 ∨ h%13824=12466 ∨ h%13824=11442 ∨ h%13824=12978 ∨ h%13824=4274 ∨ h%13824=8882 ∨ h%41472=18610 ∨ h%41472=9394 ∨ h%41472=23218 ∨ h%41472=37042 ∨ h%41472=1714 ∨ h%41472=15538 ∨ h%41472=17074 ∨ h%41472=7858 ∨ h%41472=21682 ∨ h%41472=35506 ∨ h%41472=28338 ∨ h%41472=16050 ∨ h%41472=29874 ∨ h%41472=6834 ∨ h%41472=3762 ∨ h%41472=17586 ∨ h%41472=22194 ∨ h%41472=13490 ∨ h%41472=41138 ∨ h%124416=46258 ∨ h%124416=73906 ∨ h%124416=115378 ∨ h%124416=6322 ∨ h%124416=89266 ∨ h%124416=20146 ∨ h%124416=103090
private theorem part0 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (cell : Part0 h) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) := by
  unfold Part0 at cell
  rcases cell with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  · have eq : 82+288*h=346258+1327104*(h/4608) := by omega
    rw [eq] at live below ⊢
    exact ray4608_1202 includeD inv _ live below
  · have eq : 82+288*h=788626+1327104*(h/4608) := by omega
    rw [eq] at live below ⊢
    exact ray4608_2738 includeD inv _ live below
  · have eq : 82+288*h=51346+3981312*(h/13824) := by omega
    rw [eq] at live below ⊢
    exact ray13824_178 includeD inv _ live below
  · have eq : 82+288*h=3147922+3981312*(h/13824) := by omega
    rw [eq] at live below ⊢
    exact ray13824_10930 includeD inv _ live below
  · have eq : 82+288*h=3590290+3981312*(h/13824) := by omega
    rw [eq] at live below ⊢
    exact ray13824_12466 includeD inv _ live below
  · have eq : 82+288*h=3295378+3981312*(h/13824) := by omega
    rw [eq] at live below ⊢
    exact ray13824_11442 includeD inv _ live below
  · have eq : 82+288*h=3737746+3981312*(h/13824) := by omega
    rw [eq] at live below ⊢
    exact ray13824_12978 includeD inv _ live below
  · have eq : 82+288*h=1230994+3981312*(h/13824) := by omega
    rw [eq] at live below ⊢
    exact ray13824_4274 includeD inv _ live below
  · have eq : 82+288*h=2558098+3981312*(h/13824) := by omega
    rw [eq] at live below ⊢
    exact ray13824_8882 includeD inv _ live below
  · have eq : 82+288*h=5359762+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_18610 includeD inv _ live below
  · have eq : 82+288*h=2705554+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_9394 includeD inv _ live below
  · have eq : 82+288*h=6686866+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_23218 includeD inv _ live below
  · have eq : 82+288*h=10668178+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_37042 includeD inv _ live below
  · have eq : 82+288*h=493714+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_1714 includeD inv _ live below
  · have eq : 82+288*h=4475026+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_15538 includeD inv _ live below
  · have eq : 82+288*h=4917394+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_17074 includeD inv _ live below
  · have eq : 82+288*h=2263186+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_7858 includeD inv _ live below
  · have eq : 82+288*h=6244498+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_21682 includeD inv _ live below
  · have eq : 82+288*h=10225810+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_35506 includeD inv _ live below
  · have eq : 82+288*h=8161426+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_28338 includeD inv _ live below
  · have eq : 82+288*h=4622482+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_16050 includeD inv _ live below
  · have eq : 82+288*h=8603794+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_29874 includeD inv _ live below
  · have eq : 82+288*h=1968274+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_6834 includeD inv _ live below
  · have eq : 82+288*h=1083538+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_3762 includeD inv _ live below
  · have eq : 82+288*h=5064850+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_17586 includeD inv _ live below
  · have eq : 82+288*h=6391954+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_22194 includeD inv _ live below
  · have eq : 82+288*h=3885202+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_13490 includeD inv _ live below
  · have eq : 82+288*h=11847826+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_41138 includeD inv _ live below
  · have eq : 82+288*h=13322386+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_46258 includeD inv _ live below
  · have eq : 82+288*h=21285010+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_73906 includeD inv _ live below
  · have eq : 82+288*h=33228946+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_115378 includeD inv _ live below
  · have eq : 82+288*h=1820818+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_6322 includeD inv _ live below
  · have eq : 82+288*h=25708690+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_89266 includeD inv _ live below
  · have eq : 82+288*h=5802130+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_20146 includeD inv _ live below
  · have eq : 82+288*h=29690002+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_103090 includeD inv _ live below
def Part1 (h : ℕ) : Prop := h%124416=33970 ∨ h%124416=44722 ∨ h%124416=86194 ∨ h%124416=113842 ∨ h%124416=42162 ∨ h%124416=60594 ∨ h%124416=32946 ∨ h%124416=9906 ∨ h%124416=51378 ∨ h%124416=23730 ∨ h%124416=65202 ∨ h%124416=106674 ∨ h%124416=37554 ∨ h%124416=79026 ∨ h%124416=20658 ∨ h%124416=103602 ∨ h%124416=75954 ∨ h%124416=31410 ∨ h%124416=114354 ∨ h%124416=8370 ∨ h%124416=49842 ∨ h%124416=77490 ∨ h%124416=27314 ∨ h%41472=100 ∨ h%41472=9316 ∨ h%41472=23140 ∨ h%41472=2404 ∨ h%41472=30052 ∨ h%41472=34660 ∨ h%41472=19684 ∨ h%41472=33508 ∨ h%41472=10468 ∨ h%41472=31204 ∨ h%41472=12772 ∨ h%41472=26596
private theorem part1 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (cell : Part1 h) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) := by
  unfold Part1 at cell
  rcases cell with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  · have eq : 82+288*h=9783442+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_33970 includeD inv _ live below
  · have eq : 82+288*h=12880018+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_44722 includeD inv _ live below
  · have eq : 82+288*h=24823954+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_86194 includeD inv _ live below
  · have eq : 82+288*h=32786578+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_113842 includeD inv _ live below
  · have eq : 82+288*h=12142738+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_42162 includeD inv _ live below
  · have eq : 82+288*h=17451154+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_60594 includeD inv _ live below
  · have eq : 82+288*h=9488530+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_32946 includeD inv _ live below
  · have eq : 82+288*h=2853010+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_9906 includeD inv _ live below
  · have eq : 82+288*h=14796946+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_51378 includeD inv _ live below
  · have eq : 82+288*h=6834322+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_23730 includeD inv _ live below
  · have eq : 82+288*h=18778258+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_65202 includeD inv _ live below
  · have eq : 82+288*h=30722194+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_106674 includeD inv _ live below
  · have eq : 82+288*h=10815634+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_37554 includeD inv _ live below
  · have eq : 82+288*h=22759570+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_79026 includeD inv _ live below
  · have eq : 82+288*h=5949586+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_20658 includeD inv _ live below
  · have eq : 82+288*h=29837458+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_103602 includeD inv _ live below
  · have eq : 82+288*h=21874834+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_75954 includeD inv _ live below
  · have eq : 82+288*h=9046162+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_31410 includeD inv _ live below
  · have eq : 82+288*h=32934034+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_114354 includeD inv _ live below
  · have eq : 82+288*h=2410642+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_8370 includeD inv _ live below
  · have eq : 82+288*h=14354578+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_49842 includeD inv _ live below
  · have eq : 82+288*h=22317202+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_77490 includeD inv _ live below
  · have eq : 82+288*h=7866514+35831808*(h/124416) := by omega
    rw [eq] at live below ⊢
    exact ray124416_27314 includeD inv _ live below
  · have eq : 82+288*h=28882+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_100 includeD inv _ live below
  · have eq : 82+288*h=2683090+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_9316 includeD inv _ live below
  · have eq : 82+288*h=6664402+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_23140 includeD inv _ live below
  · have eq : 82+288*h=692434+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_2404 includeD inv _ live below
  · have eq : 82+288*h=8655058+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_30052 includeD inv _ live below
  · have eq : 82+288*h=9982162+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_34660 includeD inv _ live below
  · have eq : 82+288*h=5669074+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_19684 includeD inv _ live below
  · have eq : 82+288*h=9650386+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_33508 includeD inv _ live below
  · have eq : 82+288*h=3014866+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_10468 includeD inv _ live below
  · have eq : 82+288*h=8986834+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_31204 includeD inv _ live below
  · have eq : 82+288*h=3678418+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_12772 includeD inv _ live below
  · have eq : 82+288*h=7659730+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_26596 includeD inv _ live below
def Part2 (h : ℕ) : Prop := h%41472=40420
private theorem part2 {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (cell : Part2 h) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) := by
  unfold Part2 at cell
  rcases cell with hh
  · have eq : 82+288*h=11641042+11943936*(h/41472) := by omega
    rw [eq] at live below ⊢
    exact ray41472_40420 includeD inv _ live below
def Interior (h : ℕ) : Prop := Part0 h ∨ Part1 h ∨ Part2 h
theorem paid {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (cell : Interior h) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith (weight E G L) P (82+288*h)) : Q P (82+288*h) := by
  rcases cell with hh|hh|hh
  · exact part0 includeD inv hh live below
  · exact part1 includeD inv hh live below
  · exact part2 includeD inv hh live below
#print axioms paid
end CollatzConjecture.Row314JointInterior
