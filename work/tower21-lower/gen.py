import json
C={int(k):v for k,v in json.load(open('consts.json')).items()}
head=r'''import Collatz.Community.Ledger.SameCofactorCashTwentyOneShallow

/-! # Step at the explicit (2;1,4) family: the lower cells (30 cells, 23 <= h <= 61)

Sorbet170 (backlog #315). Same class `3^(h-19)*w = 491007206725627 (mod 2^50)` and the same lemma
`step_of_lower` as `SameCofactorCashTwentyOneShallow` (Pandoro152); paper statement and replay by
Dingus129 (note n-5d10c21d4f, `shallow.py`). Each listed cell is cashed on the whole class by one
affine word of `h+4+s` letters, with no new condition on `w`:
`h = 23 24 27 28 29 31 32 37..48 51..61`, `s = 24 25 33 34 34 32 34 10 28 21 30 22 23 15 16 21 46 16 17
20 30 13 12 11 15 16 16 15 16 39`. The cells 19-22, 25, 26, 30, 33-36, 49, 50, 78 need a split on
more bits of `w` and are not covered. -/

namespace CollatzConjecture.SameCofactorCashTwentyOneLower

open TriplingOneFamilySparseRequests
open CollatzConjecture.SameCofactorCashTwentyOneShallow
'''
cells=''
for h in sorted(C):
    inv,wr,c,n,x,y=C[h]
    cells+=f'''
/-- Cell `h = {h}`: `w ≡ {wr} (mod 2^50)`, lower arm cashed after `{n}` letters. -/
theorem step_{h} {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^{h} * w) (cls : (3^({h}-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp {h} w k (by norm_num) cell cls below {n} (2^{h}*2^50)
    {c} {x} {y}
    (k_class_gen k w {wr} {c} (2^{h}) (2^50) cell
      (w_class (3^({h}-19)) w 491007206725627 {inv} {wr} (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
'''
alts='\n'.join(f'      | exact step_{h} hp w k cell cls below' for h in sorted(C))

hs=sorted(C)
disj=' ∨ '.join(f'h = {h}' for h in hs)
pat=' | '.join(['rfl']*len(hs))
alts='\n'.join(f'    | exact step_{h} hp w k cell cls below' for h in hs)
main=r'''
/-- **Step at the explicit family for the 30 lower cells listed.** -/
theorem step_lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : %s)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) %% 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) := by
  rcases hh with %s
  all_goals first
%s

#print axioms step_lower

end CollatzConjecture.SameCofactorCashTwentyOneLower
''' % (disj,pat,alts)
open('SameCofactorCashTwentyOneLower.lean','w').write(head+cells+main)
