import Collatz.Community.Ledger.Row314CarrySixWidePage00
import Collatz.Community.Ledger.Row314CarrySixWidePage01
import Collatz.Community.Ledger.Row314CarrySixWidePage02
import Collatz.Community.Ledger.Row314CarrySixWidePage03
import Collatz.Community.Ledger.Row314CarrySixWidePage04
import Collatz.Community.Ledger.Row314CarrySixWidePage05
import Collatz.Community.Ledger.Row314CarrySixWidePage06
import Collatz.Community.Ledger.Row314CarrySixWidePage07
import Collatz.Community.Ledger.Row314CarrySixWidePage08
import Collatz.Community.Ledger.Row314CarrySixWidePage09
import Collatz.Community.Ledger.Row314CarrySixWidePage10
import Collatz.Community.Ledger.Row314CarrySixWidePage11
import Collatz.Community.Ledger.Row314CarrySixWidePage12
import Collatz.Community.Ledger.Row314CarrySixWidePage13
import Collatz.Community.Ledger.Row314CarrySixWidePage14
import Collatz.Community.Ledger.Row314CarrySixWidePage15
import Collatz.Community.Ledger.Row314CarrySixWidePage16
import Collatz.Community.Ledger.Row314CarrySixWidePage17
import Collatz.Community.Ledger.Row314CarrySixWidePage18
import Collatz.Community.Ledger.Row314CarrySixWidePage19
import Collatz.Community.Ledger.Row314CarrySixWidePage20
namespace CollatzConjecture.Row314CarrySixWide
open Row314WideSix
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314FlexiblePrice (weight price)
open private LowForm low_at replay from Collatz.Community.Ledger.Row314FootCore
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option exponentiation.threshold 2048
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000
theorem replacement {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (shield : Shield W S A X G L) (z : ℕ) (live : Live (129970+373248*z))
    (below : TriplingAgreementBelowWith W P (129970+373248*z)) : Q P (129970+373248*z) := by
  have lim : z%81<81 := Nat.mod_lt _ (by decide)
  interval_cases v : z%81
  · have eq : 129970+373248*z=129970+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child0 inv shield _ live below
  · have eq : 129970+373248*z=503218+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child1 inv shield _ live below
  · have eq : 129970+373248*z=876466+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child2 inv shield _ live below
  · have eq : 129970+373248*z=1249714+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child3 inv shield _ live below
  · have eq : 129970+373248*z=1622962+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child4 inv shield _ live below
  · have eq : 129970+373248*z=1996210+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child5 inv shield _ live below
  · have eq : 129970+373248*z=2369458+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child6 inv shield _ live below
  · have eq : 129970+373248*z=2742706+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child7 inv shield _ live below
  · have eq : 129970+373248*z=3115954+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child8 inv shield _ live below
  · have eq : 129970+373248*z=3489202+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child9 inv shield _ live below
  · have eq : 129970+373248*z=3862450+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child10 inv shield _ live below
  · have eq : 129970+373248*z=4235698+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child11 inv shield _ live below
  · have eq : 129970+373248*z=4608946+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child12 inv shield _ live below
  · have eq : 129970+373248*z=4982194+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child13 inv shield _ live below
  · have eq : 129970+373248*z=5355442+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child14 inv shield _ live below
  · have eq : 129970+373248*z=5728690+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child15 inv shield _ live below
  · have eq : 129970+373248*z=6101938+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child16 inv shield _ live below
  · have eq : 129970+373248*z=6475186+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child17 inv shield _ live below
  · have eq : 129970+373248*z=6848434+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child18 inv shield _ live below
  · have eq : 129970+373248*z=7221682+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child19 inv shield _ live below
  · have eq : 129970+373248*z=7594930+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child20 inv shield _ live below
  · have eq : 129970+373248*z=7968178+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child21 inv shield _ live below
  · have eq : 129970+373248*z=8341426+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child22 inv shield _ live below
  · have eq : 129970+373248*z=8714674+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child23 inv shield _ live below
  · have eq : 129970+373248*z=9087922+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child24 inv shield _ live below
  · have eq : 129970+373248*z=9461170+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child25 inv shield _ live below
  · have eq : 129970+373248*z=9834418+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child26 inv shield _ live below
  · have eq : 129970+373248*z=10207666+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child27 inv shield _ live below
  · have eq : 129970+373248*z=10580914+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child28 inv shield _ live below
  · have eq : 129970+373248*z=10954162+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child29 inv shield _ live below
  · have eq : 129970+373248*z=11327410+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child30 inv shield _ live below
  · have eq : 129970+373248*z=11700658+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child31 inv shield _ live below
  · have eq : 129970+373248*z=12073906+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child32 inv shield _ live below
  · have eq : 129970+373248*z=12447154+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child33 inv shield _ live below
  · have eq : 129970+373248*z=12820402+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child34 inv shield _ live below
  · have eq : 129970+373248*z=13193650+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child35 inv shield _ live below
  · have eq : 129970+373248*z=13566898+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child36 inv shield _ live below
  · have eq : 129970+373248*z=13940146+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child37 inv shield _ live below
  · have eq : 129970+373248*z=14313394+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child38 inv shield _ live below
  · have eq : 129970+373248*z=14686642+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child39 inv shield _ live below
  · have eq : 129970+373248*z=15059890+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child40 inv shield _ live below
  · have eq : 129970+373248*z=15433138+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child41 inv shield _ live below
  · have eq : 129970+373248*z=15806386+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child42 inv shield _ live below
  · have eq : 129970+373248*z=16179634+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child43 inv shield _ live below
  · have eq : 129970+373248*z=16552882+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child44 inv shield _ live below
  · have eq : 129970+373248*z=16926130+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child45 inv shield _ live below
  · have eq : 129970+373248*z=17299378+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child46 inv shield _ live below
  · have eq : 129970+373248*z=17672626+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child47 inv shield _ live below
  · have eq : 129970+373248*z=18045874+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child48 inv shield _ live below
  · have eq : 129970+373248*z=18419122+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child49 inv shield _ live below
  · have eq : 129970+373248*z=18792370+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child50 inv shield _ live below
  · have eq : 129970+373248*z=19165618+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child51 inv shield _ live below
  · have eq : 129970+373248*z=19538866+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child52 inv shield _ live below
  · have eq : 129970+373248*z=19912114+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child53 inv shield _ live below
  · have eq : 129970+373248*z=20285362+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child54 inv shield _ live below
  · have eq : 129970+373248*z=20658610+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child55 inv shield _ live below
  · have eq : 129970+373248*z=21031858+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child56 inv shield _ live below
  · have eq : 129970+373248*z=21405106+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child57 inv shield _ live below
  · have eq : 129970+373248*z=21778354+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child58 inv shield _ live below
  · have eq : 129970+373248*z=22151602+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child59 inv shield _ live below
  · have eq : 129970+373248*z=22524850+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child60 inv shield _ live below
  · have eq : 129970+373248*z=22898098+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child61 inv shield _ live below
  · have eq : 129970+373248*z=23271346+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child62 inv shield _ live below
  · have eq : 129970+373248*z=23644594+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child63 inv shield _ live below
  · have eq : 129970+373248*z=24017842+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child64 inv shield _ live below
  · have eq : 129970+373248*z=24391090+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child65 inv shield _ live below
  · have eq : 129970+373248*z=24764338+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child66 inv shield _ live below
  · have eq : 129970+373248*z=25137586+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child67 inv shield _ live below
  · have eq : 129970+373248*z=25510834+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child68 inv shield _ live below
  · have eq : 129970+373248*z=25884082+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child69 inv shield _ live below
  · have eq : 129970+373248*z=26257330+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child70 inv shield _ live below
  · have eq : 129970+373248*z=26630578+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child71 inv shield _ live below
  · have eq : 129970+373248*z=27003826+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child72 inv shield _ live below
  · have eq : 129970+373248*z=27377074+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child73 inv shield _ live below
  · have eq : 129970+373248*z=27750322+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child74 inv shield _ live below
  · have eq : 129970+373248*z=28123570+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child75 inv shield _ live below
  · have eq : 129970+373248*z=28496818+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child76 inv shield _ live below
  · have eq : 129970+373248*z=28870066+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child77 inv shield _ live below
  · have eq : 129970+373248*z=29243314+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child78 inv shield _ live below
  · have eq : 129970+373248*z=29616562+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child79 inv shield _ live below
  · have eq : 129970+373248*z=29989810+30233088*(z/81) := by omega
    rw [eq] at live below ⊢
    exact child80 inv shield _ live below

#print axioms replacement

end CollatzConjecture.Row314CarrySixWide
