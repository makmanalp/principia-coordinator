
theorem lane_mod (z m k : ℕ) (h : 21134460321792 = m*k) : lane z % m = 24999058 % m := by
  have e : lane z = 24999058 + m*(k*z) := by
    unfold lane
    rw [← Nat.mul_assoc, ← h]
  rw [e, Nat.add_mul_mod_self_left]

theorem lane_phase (z : ℕ) : lane z % 21134460321792 = 24999058 :=
  (Nat.add_mul_mod_self_left 24999058 21134460321792 z).trans (by decide)

theorem lane_in (z : ℕ) : In target (lane z) := (lane_phase z).trans (by decide)

theorem lane_own (z : ℕ) : OwnOne (lane z) := by
  unfold OwnOne
  rw [lane_mod z 576 36691771392 (by norm_num), lane_mod z 147456 143327232 (by norm_num)]
  decide

/-- Every terminal of the book that lies on the target lane comes from one of three header
classes. -/
theorem used_owner {i u c : ℕ} (used : Row314CompFiveGraph.Used i u c) (hit : In target c) :
    ∃ r ∈ bad i, In r u := by
  classical
  by_contra hno
  refine Row314GraphModularAvoid.safe (graph := Row314CompFiveGraph.book.get) (header := header)
    (target := target) (bad := bad) ?_ used ?_ hit
  · intro j n found
    have ok := checks j n found
    rwa [Nat.zero_add] at ok
  · intro r mem hr
    exact hno ⟨r, mem, hr⟩

theorem owner_of_bad {i u : ℕ} {d : Claim} (hd : header i = some d) {r : Ray}
    (mem : r ∈ bad i) (hr : In r u) : value d.form u % 1486016741376 = 1757746 := by
  unfold bad at mem
  split_ifs at mem with h87 h1960 h1987
  · subst h87
    rw [show header 87 = some ⟨⟨15922,124416⟩,5435931856⟩ from rfl] at hd
    cases Option.some.inj hd
    rw [List.mem_singleton] at mem
    subst mem
    have hr' : u % 11943936 = 14 := hr
    obtain ⟨k, rfl⟩ : ∃ k, u = 14 + 11943936*k := ⟨u/11943936, by omega⟩
    show (15922 + 124416*(14 + 11943936*k)) % 1486016741376 = 1757746
    rw [show 15922 + 124416*(14 + 11943936*k) = 1757746 + 1486016741376*k by ring,
      Nat.add_mul_mod_self_left]
  · subst h1960
    rw [show header 1960 = some ⟨⟨264754,746496⟩,26512177⟩ from rfl] at hd
    cases Option.some.inj hd
    rw [List.mem_singleton] at mem
    subst mem
    have hr' : u % 1990656 = 2 := hr
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 + 1990656*k := ⟨u/1990656, by omega⟩
    show (264754 + 746496*(2 + 1990656*k)) % 1486016741376 = 1757746
    rw [show 264754 + 746496*(2 + 1990656*k) = 1757746 + 1486016741376*k by ring,
      Nat.add_mul_mod_self_left]
  · subst h1987
    rw [show header 1987 = some ⟨⟨15922,124416⟩,1811977274⟩ from rfl] at hd
    cases Option.some.inj hd
    rw [List.mem_singleton] at mem
    subst mem
    have hr' : u % 11943936 = 14 := hr
    obtain ⟨k, rfl⟩ : ∃ k, u = 14 + 11943936*k := ⟨u/11943936, by omega⟩
    show (15922 + 124416*(14 + 11943936*k)) % 1486016741376 = 1757746
    rw [show 15922 + 124416*(14 + 11943936*k) = 1757746 + 1486016741376*k by ring,
      Nat.add_mul_mod_self_left]
  · simp at mem

/-! ## Foot and LowDonors exclusions (the pattern of Row314CrossBranch3247Payment) -/

def avoids (m r : ℕ) (gs : List Gate) : Bool := gs.all fun g =>
  decide (r % Nat.gcd m g.form.slope ≠ g.form.constant % Nat.gcd m g.form.slope)

theorem all_foot_checks {gs : List Gate} (known : CompanionBook gs) :
    avoids 21134460321792 24999058 gs = true ∧ avoids 1486016741376 1757746 gs = true := by
  cases known <;> decide +kernel

theorem hull_apart {m r b s a : ℕ}
    (apart : r % Nat.gcd m s ≠ a % Nat.gcd m s)
    (phase : b % m = r) (hit : b % s = a % s) : False := by
  have eq₁ : b % Nat.gcd m s = r % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) phase
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m s)] at e
    exact e
  have eq₂ : b % Nat.gcd m s = a % Nat.gcd m s := by
    have e := congrArg (fun x => x % Nat.gcd m s) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m s)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

theorem no_foot_of {m r b : ℕ}
    (checks : ∀ gs, CompanionBook gs → avoids m r gs = true)
    (phase : b % m = r) : ¬Foot b := by
  rintro ⟨gs,known,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (checks gs known) g mem)
  exact hull_apart apart phase hit

theorem lane_off_foot (z : ℕ) : ¬Foot (lane z) :=
  no_foot_of (fun _ h => (all_foot_checks h).1) (lane_phase z)

theorem owner_not_foot {b : ℕ} (hb : b % 1486016741376 = 1757746) : ¬Foot b :=
  no_foot_of (fun _ h => (all_foot_checks h).2) hb

theorem all_cheap_checks {gs : List Gate} (known : Row314JointCheap.Known gs) :
    avoids 1486016741376 1757746 gs = true := by
  cases known <;> decide +kernel

theorem owner_not_cheap {b : ℕ} (hb : b % 1486016741376 = 1757746) :
    ¬Row314JointCheap.ExtraCheap b := by
  rintro ⟨gs,known,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (all_cheap_checks known) g mem)
  exact hull_apart apart hb hit

def receiptAvoids (m r : ℕ) (rs : List Row314FootInterior.Receipt) : Bool := rs.all fun a =>
  decide (r % Nat.gcd m a.gate.form.slope ≠ a.gate.form.constant % Nat.gcd m a.gate.form.slope)

theorem all_interior_checks {rs : List Row314FootInterior.Receipt}
    (known : Row314JointInterior.PathData rs) :
    receiptAvoids 1486016741376 1757746 rs = true := by
  cases known <;> decide +kernel

theorem owner_not_interior {b : ℕ} (hb : b % 1486016741376 = 1757746) :
    ¬Row314JointInterior.Donors b := by
  rintro ⟨rs,known,r,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp (all_interior_checks known) r mem)
  exact hull_apart apart hb hit

theorem owner_not_low {b : ℕ} (hb : b % 1486016741376 = 1757746) :
    ¬Row314LocalizedFootprints.LowDonors b := by
  intro hit
  rcases Row314LocalizedFootprints.lowDonors_subset hit with cheap | interior
  · exact owner_not_cheap hb cheap
  · exact owner_not_interior hb interior

theorem owner_mod {b : ℕ} (hb : b % 1486016741376 = 1757746) (m : ℕ) (hm : m ∣ 1486016741376) :
    b % m = 1757746 % m := by
  rw [← Nat.mod_mod_of_dvd b hm, hb]

/-- The original `Keep` fails on the whole owner progression `1757746 + 1486016741376 w`. -/
theorem owner_not_keep {b : ℕ} (hb : b % 1486016741376 = 1757746) : ¬Keep b := by
  intro held
  have m1 := owner_mod hb 82944 ⟨17915904, rfl⟩
  have m2 := owner_mod hb 497664 ⟨2985984, rfl⟩
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mp held with low | middle
  · rcases low with donor | legacy | image
    · exact owner_not_low hb donor
    · obtain ⟨v,eq,_⟩ := legacy
      change b = 82+288*(127+288*v) at eq
      rw [eq] at m1
      omega
    · obtain ⟨v,eq,_⟩ := image
      change b = 82+288*(1007+1728*v) at eq
      rw [eq] at m2
      omega
  · rcases middle with footprint | image
    · exact owner_not_foot hb footprint
    · obtain ⟨v,eq,_⟩ := image
      change b = 82+288*(1007+1728*v) at eq
      rw [eq] at m2
      omega

/-- No actual owner discounts any terminal of the lane, uniformly in `extra`. -/
theorem not_mark (extra : ℕ → Prop) (z : ℕ) : ¬Row314NestedSiblingRule.Mark extra (lane z) := by
  rintro ⟨_,h,_,res,five,⟨c0,chosen,used,_⟩,_⟩
  obtain ⟨contact,selected,hdr,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have physical : value c0.claim.form c0.parameter = parent h :=
    address.trans (by unfold parent; omega)
  obtain ⟨r,mem,hr⟩ := used_owner used (lane_in z)
  have hb := owner_of_bad hdr mem hr
  rw [physical] at hb
  rcases res.1 with ⟨even,_⟩ | ⟨_,held⟩
  · omega
  · exact owner_not_keep hb held

theorem no_shield {c : ℕ} (off : ¬Foot c) : ¬Shield c :=
  fun held => off (Row314RebookedFootprints.shield_foot
    (Row314TwoFamilyIndependentFootprints.previous_shield held))

/-- Original-price payment on the lane: for every invariant `P`, every `extra` and every `z`. -/
theorem pay {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : Below (Row314NestedSiblingRule.price extra) P (lane z)) : Q P (lane z) :=
  Row314OwnerFloorDiscount.unmarked_unshielded inv (lane_own z) (no_shield (lane_off_foot z))
    (not_mark extra z) below

/-- The same statement with the lane written out. -/
theorem pay_explicit {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (below : Below (Row314NestedSiblingRule.price extra) P (24999058 + 21134460321792*z)) :
    Q P (24999058 + 21134460321792*z) :=
  pay inv z below

#print axioms not_mark
#print axioms pay
end CollatzConjecture.Row314OffFootOwnerLane
