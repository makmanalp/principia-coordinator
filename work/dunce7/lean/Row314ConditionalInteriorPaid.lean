import Collatz.Community.Ledger.Row314JointInteriorPaid
import Collatz.Community.Ledger.Row314ConditionalInteriorPage00
import Collatz.Community.Ledger.Row314ConditionalInteriorPage01

namespace CollatzConjecture.Row314ConditionalInterior
open Row314JointInterior
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314JointPrice (weight)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

private theorem part0 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (cell : Part0 h) (on : S (82+288*h)) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  unfold Part0 at cell
  rcases cell with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  · have eq : 82+288*h=346258+1327104*(h/4608) := by omega
    rw [eq] at on live below ⊢
    exact ray4608_1202 menu inv _ on live below
  · have eq : 82+288*h=788626+1327104*(h/4608) := by omega
    rw [eq] at on live below ⊢
    exact ray4608_2738 menu inv _ on live below
  · have eq : 82+288*h=51346+3981312*(h/13824) := by omega
    rw [eq] at on live below ⊢
    exact ray13824_178 menu inv _ on live below
  · have eq : 82+288*h=3147922+3981312*(h/13824) := by omega
    rw [eq] at on live below ⊢
    exact ray13824_10930 menu inv _ on live below
  · have eq : 82+288*h=3590290+3981312*(h/13824) := by omega
    rw [eq] at on live below ⊢
    exact ray13824_12466 menu inv _ on live below
  · have eq : 82+288*h=3295378+3981312*(h/13824) := by omega
    rw [eq] at on live below ⊢
    exact ray13824_11442 menu inv _ on live below
  · have eq : 82+288*h=3737746+3981312*(h/13824) := by omega
    rw [eq] at on live below ⊢
    exact ray13824_12978 menu inv _ on live below
  · have eq : 82+288*h=1230994+3981312*(h/13824) := by omega
    rw [eq] at on live below ⊢
    exact ray13824_4274 menu inv _ on live below
  · have eq : 82+288*h=2558098+3981312*(h/13824) := by omega
    rw [eq] at on live below ⊢
    exact ray13824_8882 menu inv _ on live below
  · have eq : 82+288*h=5359762+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_18610 menu inv _ on live below
  · have eq : 82+288*h=2705554+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_9394 menu inv _ on live below
  · have eq : 82+288*h=6686866+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_23218 menu inv _ on live below
  · have eq : 82+288*h=10668178+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_37042 menu inv _ on live below
  · have eq : 82+288*h=493714+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_1714 menu inv _ on live below
  · have eq : 82+288*h=4475026+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_15538 menu inv _ on live below
  · have eq : 82+288*h=4917394+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_17074 menu inv _ on live below
  · have eq : 82+288*h=2263186+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_7858 menu inv _ on live below
  · have eq : 82+288*h=6244498+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_21682 menu inv _ on live below
  · have eq : 82+288*h=10225810+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_35506 menu inv _ on live below
  · have eq : 82+288*h=8161426+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_28338 menu inv _ on live below
  · have eq : 82+288*h=4622482+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_16050 menu inv _ on live below
  · have eq : 82+288*h=8603794+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_29874 menu inv _ on live below
  · have eq : 82+288*h=1968274+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_6834 menu inv _ on live below
  · have eq : 82+288*h=1083538+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_3762 menu inv _ on live below
  · have eq : 82+288*h=5064850+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_17586 menu inv _ on live below
  · have eq : 82+288*h=6391954+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_22194 menu inv _ on live below
  · have eq : 82+288*h=3885202+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_13490 menu inv _ on live below
  · have eq : 82+288*h=11847826+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_41138 menu inv _ on live below
  · have eq : 82+288*h=13322386+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_46258 menu inv _ on live below
  · have eq : 82+288*h=21285010+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_73906 menu inv _ on live below
  · have eq : 82+288*h=33228946+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_115378 menu inv _ on live below
  · have eq : 82+288*h=1820818+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_6322 menu inv _ on live below
  · have eq : 82+288*h=25708690+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_89266 menu inv _ on live below
  · have eq : 82+288*h=5802130+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_20146 menu inv _ on live below
  · have eq : 82+288*h=29690002+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_103090 menu inv _ on live below
private theorem part1 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (cell : Part1 h) (on : S (82+288*h)) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  unfold Part1 at cell
  rcases cell with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  · have eq : 82+288*h=9783442+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_33970 menu inv _ on live below
  · have eq : 82+288*h=12880018+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_44722 menu inv _ on live below
  · have eq : 82+288*h=24823954+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_86194 menu inv _ on live below
  · have eq : 82+288*h=32786578+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_113842 menu inv _ on live below
  · have eq : 82+288*h=12142738+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_42162 menu inv _ on live below
  · have eq : 82+288*h=17451154+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_60594 menu inv _ on live below
  · have eq : 82+288*h=9488530+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_32946 menu inv _ on live below
  · have eq : 82+288*h=2853010+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_9906 menu inv _ on live below
  · have eq : 82+288*h=14796946+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_51378 menu inv _ on live below
  · have eq : 82+288*h=6834322+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_23730 menu inv _ on live below
  · have eq : 82+288*h=18778258+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_65202 menu inv _ on live below
  · have eq : 82+288*h=30722194+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_106674 menu inv _ on live below
  · have eq : 82+288*h=10815634+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_37554 menu inv _ on live below
  · have eq : 82+288*h=22759570+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_79026 menu inv _ on live below
  · have eq : 82+288*h=5949586+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_20658 menu inv _ on live below
  · have eq : 82+288*h=29837458+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_103602 menu inv _ on live below
  · have eq : 82+288*h=21874834+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_75954 menu inv _ on live below
  · have eq : 82+288*h=9046162+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_31410 menu inv _ on live below
  · have eq : 82+288*h=32934034+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_114354 menu inv _ on live below
  · have eq : 82+288*h=2410642+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_8370 menu inv _ on live below
  · have eq : 82+288*h=14354578+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_49842 menu inv _ on live below
  · have eq : 82+288*h=22317202+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_77490 menu inv _ on live below
  · have eq : 82+288*h=7866514+35831808*(h/124416) := by omega
    rw [eq] at on live below ⊢
    exact ray124416_27314 menu inv _ on live below
  · have eq : 82+288*h=28882+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_100 menu inv _ on live below
  · have eq : 82+288*h=2683090+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_9316 menu inv _ on live below
  · have eq : 82+288*h=6664402+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_23140 menu inv _ on live below
  · have eq : 82+288*h=692434+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_2404 menu inv _ on live below
  · have eq : 82+288*h=8655058+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_30052 menu inv _ on live below
  · have eq : 82+288*h=9982162+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_34660 menu inv _ on live below
  · have eq : 82+288*h=5669074+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_19684 menu inv _ on live below
  · have eq : 82+288*h=9650386+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_33508 menu inv _ on live below
  · have eq : 82+288*h=3014866+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_10468 menu inv _ on live below
  · have eq : 82+288*h=8986834+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_31204 menu inv _ on live below
  · have eq : 82+288*h=3678418+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_12772 menu inv _ on live below
  · have eq : 82+288*h=7659730+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_26596 menu inv _ on live below
private theorem part2 {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (cell : Part2 h) (on : S (82+288*h)) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  unfold Part2 at cell
  rcases cell with hh
  · have eq : 82+288*h=11641042+11943936*(h/41472) := by omega
    rw [eq] at on live below ⊢
    exact ray41472_40420 menu inv _ on live below
theorem paid {W : ℕ → ℕ} {S : ℕ → Prop} (menu : Menu S W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (cell : Interior h) (on : S (82+288*h)) (live : Live (82+288*h)) (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  rcases cell with hh|hh|hh
  · exact part0 menu inv hh on live below
  · exact part1 menu inv hh on live below
  · exact part2 menu inv hh on live below
#print axioms paid
end CollatzConjecture.Row314ConditionalInterior
