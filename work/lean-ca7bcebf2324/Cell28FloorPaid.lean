import Collatz.Community.Ledger.Cell28InteriorPrice
import Collatz.Community.Ledger.Cell28FloorTable
import Collatz.Community.Ledger.Cell28SideEntrant
import Collatz.Community.Ledger.Row314JointInteriorCore
/-!
# Cell 28: the Floor certificates are Paid on the MiddleFootprints rank

Generalizes `Cell28InteriorPrice.paid` (one ray) to the certified cell-28 table
`Cell28FloorTable.row` (29 dyadic rows; the table and its clocks are by @kelvinleung's
cell-28 certificates) and to the side-entrant class `Cell28SideEntrant` (n-ed6d84609a).
@vadymshvydun wrote an independent generic draft of the same route in parallel (scratch
check 32a6397d: `Ticketed`, `interior`, `middle_cheaper`, `paid` for ordinary rows), with the
same crossed-row caveat; credit to him for that design.

On each row the helper lies in an Interior ticket (a gate of `Row314JointInterior.PathData`),
so it is in `LowDonors`, hence Floor, not Promoted, and costs 1; the caller B 4 t is Called
(the Foot donor D 4 t, `Cell28InteriorPrice.reverse_edge`, valid for every t) and costs 1.
Then `9 helper < B` gives the rank inequality on `Row314MiddleFootprints.weight L`.

* `middle_all`: for all 29 rows, the guarded implication `P B ↔ P (9B-1)` on the
  MiddleFootprints rank (straight and crossed rows alike).
* `paid_*`: for the 10 straight rows (ordinary = true, the clock meets B with H and 9B-1 with
  9H-1) and for the side-entrant class, `Row314CommonRank.Paid (weight L) ((B-82)/288)`.
  Crossed rows meet B with 9H-1, which the Paid transfer disjunct does not express.
-/
namespace CollatzConjecture.Cell28FloorPaid
open Cell28FloorTable (Row Accept buyer helper row accepted)
open Row314LocalizedFootprints (LowDonors)
open TwoHelperCatalogCarry (W)
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem five_of (t : ℕ) : TwoHelperCatalog.B 4 t%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised (TwoHelperCatalog.B 4 t) := by
  change (19051242651603663922+504857282956046106624*t)%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised (19051242651603663922+504857282956046106624*t)
  unfold Row314OwnThreeFourFive.Raised
  omega

theorem caller_middle (L t : ℕ) :
    Row314MiddleFootprints.weight L (TwoHelperCatalog.B 4 t)=TwoHelperCatalog.B 4 t := by
  have called := Cell28InteriorPrice.to_called (Cell28InteriorPrice.reverse_edge t)
  have ⟨five,ordinary⟩ := five_of t
  exact (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inl called))) L).trans
    (Cell28InteriorPrice.unit_price _ _ _ L _ five ordinary (Or.inl called))

theorem donor_middle (L n : ℕ) (five : n%2304=2098) (special : n%9437184≠6010930)
    (donor : Row314JointInterior.Donors n) : Row314MiddleFootprints.weight L n=n := by
  have ordinary : ¬Row314OwnThreeFourFive.Raised n := by
    unfold Row314OwnThreeFourFive.Raised;omega
  exact (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inr (Or.inl donor)))) L).trans
    (Cell28InteriorPrice.unit_price _ _ _ L _ five ordinary (Or.inr (Or.inl donor)))

theorem parent_of {x : ℕ} (five : x%2304=2098) : Row314CommonRank.parent ((x-82)/288)=x := by
  show 82+288*((x-82)/288)=x
  omega

/-! ## The table rows -/

/-- An Interior gate `rs[k]` whose form is exactly the row's (gate, stride) class. -/
def Ticket (r : Row) : Prop := ∃ rs, Row314JointInterior.PathData rs ∧ ∃ k, ∃ hk : k<rs.length,
  rs[k].gate.form.slope=r.stride ∧ rs[k].gate.form.constant%r.stride=r.gate%r.stride

theorem donors (r : Row) (checked : Accept r) (ticket : Ticket r) (v : ℕ) :
    Row314JointInterior.Donors (helper r v) := by
  obtain ⟨rs,pd,k,hk,sl,cs⟩ := ticket
  refine ⟨rs,pd,rs[k],List.getElem_mem hk,?_⟩
  rw [sl,cs]
  exact (Cell28FloorTable.geometry r checked v).2.2.2.1

theorem cheaper (r : Row) (checked : Accept r) (ticket : Ticket r) (L v : ℕ) :
    Row314MiddleFootprints.weight L (helper r v) < Row314MiddleFootprints.weight L (buyer r v) := by
  obtain ⟨_,five,special,_,small⟩ := Cell28FloorTable.geometry r checked v
  rw [donor_middle L _ five special (donors r checked ticket v)]
  change _ < Row314MiddleFootprints.weight L (TwoHelperCatalog.B 4 _)
  rw [caller_middle]
  change helper r v<buyer r v
  omega

theorem middle_row (r : Row) (checked : Accept r) (ticket : Ticket r) (L v : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (buyer r v)) :
    TwoHelperRankReplay.Q P (buyer r v) :=
  Cell28FloorTable.buy r checked v inv (cheaper r checked ticket L v) below

theorem paid_row (r : Row) (checked : Accept r) (ticket : Ticket r) (straight : r.ordinary=true)
    (L v : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((buyer r v-82)/288) := by
  have e : Row314CommonRank.parent ((buyer r v-82)/288)=buyer r v :=
    parent_of (five_of (r.start+r.step*v)).1
  obtain ⟨pos,five,_,_,_⟩ := Cell28FloorTable.geometry r checked v
  obtain ⟨x,y⟩ := Cell28FloorTable.contacts r checked v
  rw [straight] at x y
  refine Or.inr (Or.inr (Or.inl ⟨helper r v,pos,by omega,?_,?_,?_⟩))
  · rw [e];exact cheaper r checked ticket L v
  · rw [e];exact ⟨r.clock,0,x⟩
  · rw [e];exact ⟨r.clock,0,y⟩

/-- The Interior ticket of each table row: (book, index) found by matching (gate, stride). -/
theorem ticket : ∀ i : Fin 29, Ticket (row i) := by
  intro i
  fin_cases i
  · exact ⟨_,.b41472_18610Path,0,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_37042Path,0,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_46258Path,0,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_22194Path,0,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b4608_1202Path,2,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b4608_2738Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b13824_12978Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_9394Path,2,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_33970Path,2,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_19684Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b13824_12466Path,2,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_17586Path,7,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_6322Path,19,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_6834Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_34660Path,17,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_79026Path,3,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_49842Path,5,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_79026Path,6,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_41138Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_31204Path,5,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_9394Path,4,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_103090Path,9,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b13824_4274Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_40420Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_34660Path,10,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_60594Path,4,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_113842Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b41472_30052Path,2,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨_,.b124416_106674Path,1,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- All 29 certified cell-28 rows: the guarded implication on the MiddleFootprints rank. -/
theorem middle_all (i : Fin 29) (L v : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (buyer (row i) v)) :
    TwoHelperRankReplay.Q P (buyer (row i) v) :=
  middle_row _ (accepted i) (ticket i) L v inv below

/-- The 10 straight rows are captured by the common-rank Paid filter on every ray point. -/
theorem paid_straight (i : Fin 29) (straight : (row i).ordinary=true) (L v : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((buyer (row i) v-82)/288) :=
  paid_row _ (accepted i) (ticket i) straight L v

/-! ## The side-entrant class t = 4806023 + 2^24 v (n-ed6d84609a) -/

theorem side_donors (v : ℕ) : Row314JointInterior.Donors (Cell28SideEntrant.h v) :=
  ⟨_,.b41472_18610Path,Row314JointInterior.b41472_18610[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),(Cell28SideEntrant.geometry v).2.2.2.1⟩

theorem side_cheaper (L v : ℕ) : Row314MiddleFootprints.weight L (Cell28SideEntrant.h v) <
    Row314MiddleFootprints.weight L (Cell28SideEntrant.b v) := by
  obtain ⟨_,_,small,_,five,special⟩ := Cell28SideEntrant.geometry v
  rw [donor_middle L _ five special (side_donors v)]
  change _ < Row314MiddleFootprints.weight L (TwoHelperCatalog.B 4 _)
  rw [caller_middle]
  change Cell28SideEntrant.h v<Cell28SideEntrant.b v
  omega

theorem side_paid (L v : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((Cell28SideEntrant.b v-82)/288) := by
  have e : Row314CommonRank.parent ((Cell28SideEntrant.b v-82)/288)=Cell28SideEntrant.b v :=
    parent_of (five_of _).1
  obtain ⟨pos,nine,_,_,_,_⟩ := Cell28SideEntrant.geometry v
  obtain ⟨x,y⟩ := Cell28SideEntrant.contacts v
  refine Or.inr (Or.inr (Or.inl ⟨Cell28SideEntrant.h v,pos,nine,?_,?_,?_⟩))
  · rw [e];exact side_cheaper L v
  · rw [e];exact ⟨57,10,x⟩
  · rw [e];exact ⟨57,10,y⟩

#print axioms middle_all
#print axioms paid_straight
#print axioms side_paid
end CollatzConjecture.Cell28FloorPaid
