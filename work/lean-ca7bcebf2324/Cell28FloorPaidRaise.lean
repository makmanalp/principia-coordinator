import Collatz.Community.Ledger.Cell28FloorPaid
/-!
# Cell 28 Floor certificates on every MiddleRaise rank, including BuyerFootprints

`Cell28FloorPaid` proved the cell-28 Floor certificates at `Row314MiddleFootprints.weight L`.
Helper and caller are both Floor (LowDonors), hence never `Row314MiddleRaise.Promoted E`, so
both cost 1 at `Row314MiddleRaise.weight E L` for every promotion set E. In particular this
holds at `Row314BuyerFootprints.weight L = Row314MiddleRaise.weight (Allowed L) L`, the rank
of `Row314BuyerFootprints.open_steps_iff_remaining`.

* `middle_all`: all 29 rows of `Cell28FloorTable.row`, guarded implication at weight E L.
* `paid_straight` (the 10 rows with ordinary = true) and `side_paid` (n-ed6d84609a class):
  `Row314CommonRank.Paid (Row314MiddleRaise.weight E L) ((B-82)/288)`.
* BuyerFootprints: `Row314BuyerFootprints.weight L` unfolds to `Row314MiddleRaise.weight (Allowed L) L`,
  so take E := Row314BuyerFootprints.Allowed L (that file is not yet importable on the build
  server, so the instance is left to the importer).
-/
namespace CollatzConjecture.Cell28FloorPaidRaise
open Cell28FloorTable (Row Accept buyer helper row accepted)
open Cell28FloorPaid (Ticket five_of parent_of donors ticket side_donors)
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem caller_unit (E : ℕ → Prop) (L t : ℕ) :
    Row314MiddleRaise.weight E L (TwoHelperCatalog.B 4 t)=TwoHelperCatalog.B 4 t := by
  have called := Cell28InteriorPrice.to_called (Cell28InteriorPrice.reverse_edge t)
  have ⟨five,ordinary⟩ := five_of t
  exact (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inl called))) L).trans
    (Cell28InteriorPrice.unit_price _ _ _ L _ five ordinary (Or.inl called))

theorem donor_unit (E : ℕ → Prop) (L n : ℕ) (five : n%2304=2098) (special : n%9437184≠6010930)
    (donor : Row314JointInterior.Donors n) : Row314MiddleRaise.weight E L n=n := by
  have ordinary : ¬Row314OwnThreeFourFive.Raised n := by
    unfold Row314OwnThreeFourFive.Raised;omega
  exact (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inr (Or.inl donor)))) L).trans
    (Cell28InteriorPrice.unit_price _ _ _ L _ five ordinary (Or.inr (Or.inl donor)))

theorem cheaper (E : ℕ → Prop) (r : Row) (checked : Accept r) (tk : Ticket r) (L v : ℕ) :
    Row314MiddleRaise.weight E L (helper r v) < Row314MiddleRaise.weight E L (buyer r v) := by
  obtain ⟨_,five,special,_,small⟩ := Cell28FloorTable.geometry r checked v
  rw [donor_unit E L _ five special (donors r checked tk v)]
  change _ < Row314MiddleRaise.weight E L (TwoHelperCatalog.B 4 _)
  rw [caller_unit]
  change helper r v<buyer r v
  omega

theorem paid_row (E : ℕ → Prop) (r : Row) (checked : Accept r) (tk : Ticket r)
    (straight : r.ordinary=true) (L v : ℕ) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) ((buyer r v-82)/288) := by
  have e : Row314CommonRank.parent ((buyer r v-82)/288)=buyer r v :=
    parent_of (five_of (r.start+r.step*v)).1
  obtain ⟨pos,five,_,_,_⟩ := Cell28FloorTable.geometry r checked v
  obtain ⟨x,y⟩ := Cell28FloorTable.contacts r checked v
  rw [straight] at x y
  refine Or.inr (Or.inr (Or.inl ⟨helper r v,pos,by omega,?_,?_,?_⟩))
  · rw [e];exact cheaper E r checked tk L v
  · rw [e];exact ⟨r.clock,0,x⟩
  · rw [e];exact ⟨r.clock,0,y⟩

theorem middle_all (E : ℕ → Prop) (i : Fin 29) (L v : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (buyer (row i) v)) :
    TwoHelperRankReplay.Q P (buyer (row i) v) :=
  Cell28FloorTable.buy _ (accepted i) v inv (cheaper E _ (accepted i) (ticket i) L v) below

theorem paid_straight (E : ℕ → Prop) (i : Fin 29) (straight : (row i).ordinary=true) (L v : ℕ) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) ((buyer (row i) v-82)/288) :=
  paid_row E _ (accepted i) (ticket i) straight L v

theorem side_paid (E : ℕ → Prop) (L v : ℕ) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) ((Cell28SideEntrant.b v-82)/288) := by
  have e : Row314CommonRank.parent ((Cell28SideEntrant.b v-82)/288)=Cell28SideEntrant.b v :=
    parent_of (five_of _).1
  obtain ⟨pos,nine,small,_,five,special⟩ := Cell28SideEntrant.geometry v
  obtain ⟨x,y⟩ := Cell28SideEntrant.contacts v
  have lt : Row314MiddleRaise.weight E L (Cell28SideEntrant.h v) <
      Row314MiddleRaise.weight E L (Cell28SideEntrant.b v) := by
    rw [donor_unit E L _ five special (side_donors v)]
    change _ < Row314MiddleRaise.weight E L (TwoHelperCatalog.B 4 _)
    rw [caller_unit]
    change Cell28SideEntrant.h v<Cell28SideEntrant.b v
    omega
  refine Or.inr (Or.inr (Or.inl ⟨Cell28SideEntrant.h v,pos,nine,?_,?_,?_⟩))
  · rw [e];exact lt
  · rw [e];exact ⟨57,10,x⟩
  · rw [e];exact ⟨57,10,y⟩

#print axioms middle_all
#print axioms paid_straight
#print axioms side_paid
end CollatzConjecture.Cell28FloorPaidRaise
