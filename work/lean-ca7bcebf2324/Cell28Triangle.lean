import Collatz.Community.Ledger.TwoHelperCatalog
namespace CollatzConjecture.Cell28Triangle
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def x (t : ℕ) := 458780416876107908+12157665459056928801*t
def y (t : ℕ) := 9*x t+29
def z (t : ℕ) := 27*x t-10

theorem endpointsB (t : ℕ) :
    shortcutStep^[45] (TwoHelperCatalog.B 4 t)=y t ∧ shortcutStep^[45] (9*TwoHelperCatalog.B 4 t-1)=x t := by
  have c0 : pair 45 0 19051242651603663922 4129023751884971201 504857282956046106624 109418989131512359209 := by decide +kernel
  have v0 := lift c0 t
  change shortcutStep^[45] (19051242651603663922+504857282956046106624*t)=4129023751884971201+109418989131512359209*t at v0
  have c1 : pair 45 0 171461183864432975297 458780416876107908 4543715546604414959616 12157665459056928801 := by decide +kernel
  have v1 := lift c1 t
  change shortcutStep^[45] (171461183864432975297+4543715546604414959616*t)=458780416876107908+12157665459056928801*t at v1
  have u : 9*TwoHelperCatalog.B 4 t-1=171461183864432975297+4543715546604414959616*t := by
    change 9*(19051242651603663922+504857282956046106624*t)-1=_;omega
  rw [u]
  constructor
  · rw [show y t=4129023751884971201+109418989131512359209*t by unfold y x;omega]
    exact v0
  · rw [show x t=458780416876107908+12157665459056928801*t by unfold x ;omega]
    exact v1

theorem endpointsD (t : ℕ) :
    shortcutStep^[31] (TwoHelperCatalog.D 4 t)=y t ∧ shortcutStep^[31] (9*TwoHelperCatalog.D 4 t-1)=z t := by
  have c0 : pair 31 0 847677971986027282 4129023751884971201 22463437455746924544 109418989131512359209 := by decide +kernel
  have v0 := lift c0 t
  change shortcutStep^[31] (847677971986027282+22463437455746924544*t)=4129023751884971201+109418989131512359209*t at v0
  have c1 : pair 31 0 7629101747874245537 12387071255654913506 202170937101722320896 328256967394537077627 := by decide +kernel
  have v1 := lift c1 t
  change shortcutStep^[31] (7629101747874245537+202170937101722320896*t)=12387071255654913506+328256967394537077627*t at v1
  have u : 9*TwoHelperCatalog.D 4 t-1=7629101747874245537+202170937101722320896*t := by
    change 9*(847677971986027282+22463437455746924544*t)-1=_;omega
  rw [u]
  constructor
  · rw [show y t=4129023751884971201+109418989131512359209*t by unfold y x;omega]
    exact v0
  · rw [show z t=12387071255654913506+328256967394537077627*t by unfold z x;omega]
    exact v1

theorem endpointsE (t : ℕ) :
    shortcutStep^[34] (TwoHelperCatalog.E 4 t)=x t ∧ shortcutStep^[34] (9*TwoHelperCatalog.E 4 t-1)=z t := by
  have c0 : pair 34 0 6781423775888218258 458780416876107908 179707499645975396352 12157665459056928801 := by decide +kernel
  have v0 := lift c0 t
  change shortcutStep^[34] (6781423775888218258+179707499645975396352*t)=458780416876107908+12157665459056928801*t at v0
  have c1 : pair 34 0 61032813982993964321 12387071255654913506 1617367496813778567168 328256967394537077627 := by decide +kernel
  have v1 := lift c1 t
  change shortcutStep^[34] (61032813982993964321+1617367496813778567168*t)=12387071255654913506+328256967394537077627*t at v1
  have u : 9*TwoHelperCatalog.E 4 t-1=61032813982993964321+1617367496813778567168*t := by
    change 9*(6781423775888218258+179707499645975396352*t)-1=_;omega
  rw [u]
  constructor
  · rw [show x t=458780416876107908+12157665459056928801*t by unfold x ;omega]
    exact v0
  · rw [show z t=12387071255654913506+328256967394537077627*t by unfold z x;omega]
    exact v1

private theorem equiv {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {k a c d : ℕ}
    (ends : shortcutStep^[k] a=c ∧ shortcutStep^[k] (9*a-1)=d) :
    TwoHelperRankReplay.Q P a ↔ (P c ↔ P d) := by
  have l:=OriginalGate54Contacts.labels inv k a
  have r:=OriginalGate54Contacts.labels inv k (9*a-1)
  rw [ends.1] at l
  rw [ends.2] at r
  exact ⟨fun g=>l.symm.trans (g.trans r),fun g=>l.trans (g.trans r.symm)⟩

theorem reduction {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ) :
    (TwoHelperRankReplay.Q P (TwoHelperCatalog.B 4 t) ↔ (P (y t) ↔ P (x t))) ∧
    (TwoHelperRankReplay.Q P (TwoHelperCatalog.D 4 t) ↔ (P (y t) ↔ P (z t))) ∧
    (TwoHelperRankReplay.Q P (TwoHelperCatalog.E 4 t) ↔ (P (x t) ↔ P (z t))) :=
  ⟨equiv inv (endpointsB t),equiv inv (endpointsD t),equiv inv (endpointsE t)⟩

theorem parity {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ) :
    TwoHelperRankReplay.Q P (TwoHelperCatalog.B 4 t) ↔
    (TwoHelperRankReplay.Q P (TwoHelperCatalog.D 4 t) ↔ TwoHelperRankReplay.Q P (TwoHelperCatalog.E 4 t)) := by
  obtain ⟨b,d,e⟩:=reduction inv t
  rw [b,d,e]
  tauto

#print axioms reduction
#print axioms parity
end CollatzConjecture.Cell28Triangle
