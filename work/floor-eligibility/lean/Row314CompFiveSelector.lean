import Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

namespace CollatzConjecture.Row314CompFiveSelector
open Row314EnvelopePaths (Claim)
open Row314EnvelopeFootprint (Buyer PaidAt)
open Row314EnvelopeSelector (Tree Valid HeaderPaid IndexedPaid)

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 10000

abbrev cap : ℕ := 985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864

/-- Cover every companion-five caller with a single protected-safe footprint. -/
theorem paid {S P : ℕ → Prop} (leaves : HeaderPaid S P Row314CompFiveData.header) :
    PaidAt S P (⟨⟨2098, 2304⟩, cap⟩ : Claim) := subtree46 leaves

theorem pay {S P : ℕ → Prop} (leaves : HeaderPaid S P Row314CompFiveData.header) (t : ℕ)
    (buy : Buyer S P (cap*(2098+2304*t))) :
    P (2098+2304*t) ↔ P (9*(2098+2304*t)-1) := paid leaves t buy

#print axioms paid

end CollatzConjecture.Row314CompFiveSelector
