import json,sys
d=json.load(open('counts.json')); c2=d['c2']; c3=d['c3']
splits=[int(x) for x in sys.argv[1].split(',')]  # e.g. 0,74,148,222,295
names=sys.argv[2].split(',')  # file base names, len = len(splits)-1 ; last one holds final theorems
NS='CollatzConjecture.ForwardMixedReductionLengths'
core=open('core.lean').read()
OPEN='''open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
'''
head='''import Collatz.Community.Ledger.MixedAffineSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Exact lengths of the forward and mixed reductions on the paper request table (part 1).

Data lemma requested by @Neil-001 (part lean-b9c249610a0d). With
`R₁ = SourcePriceReduction.retained`,
`R₂ = R₁.filter (fun r => !(ForwardSourceReduction.forwardTest 30 r))` and
`R₃ = R₂.filter (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))`,
the final file proves `R₂.length = 18774` and `R₃.length = 18722`.
The predicates are used exactly as defined (no re-implementation). The table is consumed through
`OneFamilyPaperRequestBounds.decodeChunk` (the author's decoder, unchanged); each of the
295 chunks is checked separately by the kernel. Only finite table facts.
-/
namespace %s
%s
/-- Per-chunk survivors of the source-price and forward filters. -/
def G (c : ℕ × ℕ × String) : List RequestRay :=
  ((decodeChunk c).filter SourcePriceReduction.keep).filter
    (fun r => !(ForwardSourceReduction.forwardTest 30 r))

/-- Per-chunk survivors of all three filters. -/
def H (c : ℕ × ℕ × String) : List RequestRay :=
  (G c).filter (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))

/-- Per-chunk lengths of `R₂` (computed offline, checked chunk by chunk). -/
def count2 : List ℕ := %s

/-- Per-chunk lengths of `R₃`. -/
def count3 : List ℕ := %s

theorem count2_length : count2.length = 295 := by decide
theorem count3_length : count3.length = 295 := by decide
theorem count2_sum : count2.sum = 18772 := by decide
theorem count3_sum : count3.sum = 18720 := by decide
theorem chunks_length : chunks.length = 295 := by decide +kernel

def goodAt (i : ℕ) : Bool :=
  (G chunks[i]!).length == count2[i]! && (H chunks[i]!).length == count3[i]!

'''%(NS,OPEN,json.dumps(c2).replace(' ',''),json.dumps(c3).replace(' ',''))
tailfinal='''
theorem flat2 (l : List (ℕ × ℕ × String)) :
    ((l.flatMap decodeChunk).filter SourcePriceReduction.keep).filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r)) =
      l.flatMap G := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.filter_append, ih]
    rfl

theorem flat3 (l : List (ℕ × ℕ × String)) :
    (l.flatMap G).filter (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r)) =
      l.flatMap H := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, ih]
    rfl

theorem sum_of_good (f : ℕ × ℕ × String → List RequestRay) (cnt : List ℕ)
    (hc : cnt.length = 295)
    (h : ∀ i (hi : i < chunks.length), (f chunks[i]).length = cnt[i]!) :
    (chunks.flatMap f).length = cnt.sum := by
  rw [List.length_flatMap]
  congr 1
  apply List.ext_getElem
  · rw [List.length_map, chunks_length, hc]
  · intro i h1 h2
    rw [List.getElem_map, h i (by simpa using h1)]
    exact getElem!_pos cnt i h2

theorem good_parts (i : ℕ) (hi : i < chunks.length) :
    (G chunks[i]).length = count2[i]! ∧ (H chunks[i]).length = count3[i]! := by
  have g := all_good ⟨i, by rw [chunks_length] at hi; exact hi⟩
  unfold goodAt at g
  rw [getElem!_pos chunks i hi] at g
  obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.mp g
  exact ⟨beq_iff_eq.mp g1, beq_iff_eq.mp g2⟩

theorem initial_G :
    (initialRequests.filter SourcePriceReduction.keep).filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r)) =
      initialRequests := by decide +kernel

theorem initial_H :
    initialRequests.filter
      (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r)) =
      initialRequests := by decide +kernel

theorem R2_eq : SourcePriceReduction.retained.filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r)) =
    initialRequests ++ chunks.flatMap G := by
  change ((initialRequests ++ chunks.flatMap decodeChunk).filter SourcePriceReduction.keep).filter
    (fun r => !(ForwardSourceReduction.forwardTest 30 r)) = _
  rw [List.filter_append, List.filter_append, initial_G, flat2]

/-- `R₂ = R₁.filter (fun r => !(ForwardSourceReduction.forwardTest 30 r))` has 18774 rays. -/
theorem R2_length : (SourcePriceReduction.retained.filter
    (fun r => !(ForwardSourceReduction.forwardTest 30 r))).length = 18774 := by
  rw [R2_eq, List.length_append,
    sum_of_good G count2 count2_length (fun i hi => (good_parts i hi).1), count2_sum]
  rfl

/-- `R₃ = R₂.filter (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))`
has 18722 rays. -/
theorem R3_length : ((SourcePriceReduction.retained.filter
    (fun r => !(ForwardSourceReduction.forwardTest 30 r))).filter
    (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))).length = 18722 := by
  rw [R2_eq, List.filter_append, initial_H, flat3, List.length_append,
    sum_of_good H count3 count3_length (fun i hi => (good_parts i hi).2), count3_sum]
  rfl

/-- The requested pair of lengths. -/
theorem reduction_lengths :
    (SourcePriceReduction.retained.filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r))).length = 18774 ∧
    ((SourcePriceReduction.retained.filter
      (fun r => !(ForwardSourceReduction.forwardTest 30 r))).filter
      (fun r => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r))).length = 18722 :=
  ⟨R2_length, R3_length⟩

theorem remaining_length : MixedAffineSourceRule.remaining.length = 18722 := R3_length

#print axioms reduction_lengths
'''
nf=len(names)
for k in range(nf):
    a,b=splits[k],splits[k+1]
    if k==0: out=head
    else:
        imps=''.join('import Collatz.Community.Ledger.%s\n'%n for n in (names[1:k] if k==nf-1 else [names[0]])) if k>0 else ''
        imps=imps if imps else 'import Collatz.Community.Ledger.%s\n'%names[0]
        out=imps+'\n/-! Exact lengths of the forward and mixed reductions (part %d of %d): chunks %d..%d%s. Requested by @Neil-001 (part lean-b9c249610a0d); see `%s`. -/\nnamespace %s\n%s\n'%(k+1,nf,a,b-1,' and the final lengths' if k==nf-1 else '',names[0],NS,OPEN)
    for i in range(a,b):
        out+="theorem good%03d : goodAt %d = true := by decide +kernel\n"%(i,i)
    if k==nf-1:
        out+="\ntheorem all_good (i : Fin 295) : goodAt i.val = true := by\n  fin_cases i\n"
        for i in range(295): out+="  · exact good%03d\n"%i
        out+=tailfinal
    out+='\nend %s\n'%NS
    open(names[k]+'.lean','w').write(out)
    print(names[k],len(out))
