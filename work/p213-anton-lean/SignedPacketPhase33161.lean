import Collatz.Ledger.SignedPacketRuns

/-!
# The 33161 phase of the weighted 110/101 opening, with a long first one-run

Independent Lean check, for @anton's weighted opening theorem (note
n-fd33569b19), of its last entry row (n ≥ 9, a ≥ 7, k = 1): chart
(33161, −6, 1), i.e. 729·y + 729 = 33161·v, reaches Q33161 on 1^7; Q33161
(6561·y + 32449 = 33161·v) loops on 1, and 0 1^5 returns to Q33161; the
remaining language (0^{≥4} 1^{≥4}) is a closed list of states.
The definitions `State`, `Next`, `Runs`, `Stream`, `Edge.advance` and the
visitor argument are @anton's (SignedPacketRuns, SignedPacketSwitch). His
`Closed` hard-codes q ≤ 2187 and d ≤ 20000; the 33161 states reach
q = 19683 and d = 39370, so `ClosedB` takes both bounds as parameters and
`visitorB` is his `visitor` with the index Qm*M + Dm.
After the isolated zero only five ones are needed (r ≥ 5, one less than the
note's r ≥ 6), as found by the replay n-08d4e92d42.
-/

namespace CollatzConjecture.SignedPacketPhase33161

open SignedPacketSwitch SignedPacketRuns Function

/-- `Closed` with the chart bounds as parameters. -/
def ClosedB (Qm Dm : ℕ) (L : List State) (z o : ℕ) : Prop :=
  ∀ s ∈ L, 0 < s.f.a ∧ s.f.q ≤ Qm ∧ s.f.d ≤ Dm ∧
    ∀ b ∈ [0,1], (s.wait = 0 ∨ s.last = b) → ∃ t ∈ L, Next s t z o b

instance (Qm Dm : ℕ) (L : List State) (z o : ℕ) : Decidable (ClosedB Qm Dm L z o) := by
  unfold ClosedB
  infer_instance

/-- @anton's `Closed` is the instance Qm = 2187, Dm = 20000. -/
theorem closed_iff_closedB {L : List State} {z o : ℕ} :
    Closed L z o ↔ ClosedB 2187 20000 L z o := Iff.rfl

private def ReadyB (s : State) (b : ℕ → ℕ) (i : ℕ) : Prop :=
  s.last = b i ∧ ∀ j < s.wait, b (i+1+j) = s.last

/-- @anton's `visitor` for `ClosedB`. -/
theorem visitorB {Qm Dm : ℕ} {L : List State} {z o x y k : ℕ} {b v : ℕ → ℕ} {s₀ : State}
    (hc : ClosedB Qm Dm L z o) (hs : s₀ ∈ L) (hx : 0 < x)
    (hv : Stream x b v) (hr : Runs z o b) (hb : s₀.last = b 0)
    (hh : ∀ j < s₀.wait, b (1+j) = s₀.last)
    (hy : s₀.f.atValue (v 1) (shortcutStep^[k] y)) : HasUnboundedOrbit y := by
  have walk (i : ℕ) : ∃ s ∈ L, ReadyB s b i ∧
      ∃ l : ℕ, s.f.atValue (v (i+1)) (shortcutStep^[l] y) := by
    induction i with
    | zero => exact ⟨s₀,hs,⟨hb,hh⟩,k,hy⟩
    | succ i ih =>
      obtain ⟨s,hmem,⟨hl,hw⟩,l,hlv⟩ := ih
      have legal : s.wait = 0 ∨ s.last = b (i+1) := by
        by_cases h : s.wait = 0
        · exact Or.inl h
        · exact Or.inr (hw 0 (by omega)).symm
      have hd : b (i+1) ∈ ([0,1] : List ℕ) := by
        have := hr.1 (i+1)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      obtain ⟨t,ht,htl,htw,he⟩ := (hc s hmem).2.2.2 _ hd legal
      refine ⟨t,ht,⟨htl,?_⟩,3+l,?_⟩
      · intro j hj
        rw [htw] at hj
        by_cases ha : s.last = b (i+1)
        · rw [ite_eq_left ha] at hj
          rw [htl, ← ha, show i.succ+1+j = i+1+(j+1) by omega]
          exact hw (j+1) (by omega)
        · rw [ite_eq_right ha] at hj
          rw [htl, show i.succ+1+j = i+1+(j+1) by omega]
          exact hr.2 i (by rwa [hl] at ha) (j+1) (by omega)
      · rw [iterate_add_apply]
        exact Edge.advance he (hv.2 (i+1)) hlv
  have grow (i : ℕ) : i < v i := by
    induction i with
    | zero => simpa [hv.1] using hx
    | succ i ih =>
      have hi := hv.2 i
      omega
  intro M
  let i := Qm*M+Dm
  obtain ⟨s,hm,_,l,hl⟩ := walk i
  obtain ⟨ha,hq,hd,_⟩ := hc s hm
  obtain ⟨n,hn⟩ := exists_collatzIterate_eq_shortcutIterate l y
  refine ⟨n, ?_⟩
  rw [hn]
  by_contra! hyM
  have upper : s.f.q*shortcutStep^[l] y + s.f.d ≤ i :=
    Nat.add_le_add (Nat.mul_le_mul hq hyM) hd
  unfold Chart.atValue at hl
  rw [hl] at upper
  have hlower := Nat.le_mul_of_pos_left (v (i+1)) ha
  have := grow (i+1)
  omega

/-- The 33161 phase for runs (0^{≥4} 1^{≥4}), entered after 0 1 of the
return word 0 1^5 from Q33161 = ⟨33161,6561,32449,0⟩; P33161 is
⟨33161,6561,32805,0⟩. -/
def phase : List State := [
  ⟨⟨33161,19683,39370,0⟩, 1, 4⟩,
  ⟨⟨33161,6561,32854,0⟩, 1, 3⟩,
  ⟨⟨33161,6561,35365,0⟩, 1, 2⟩,
  ⟨⟨33161,19683,39010,0⟩, 1, 1⟩,
  ⟨⟨33161,6561,32449,0⟩, 1, 0⟩,
  ⟨⟨33161,2187,31311,0⟩, 0, 3⟩,
  ⟨⟨33161,2187,33858,0⟩, 0, 2⟩,
  ⟨⟨33161,6561,36450,0⟩, 0, 1⟩,
  ⟨⟨33161,6561,32805,0⟩, 0, 0⟩,
  ⟨⟨33161,19683,36130,0⟩, 1, 3⟩,
  ⟨⟨33161,6561,29209,0⟩, 1, 2⟩,
  ⟨⟨33161,6561,28804,0⟩, 1, 1⟩]

set_option maxHeartbeats 2500000 in
theorem phase_closed : ClosedB 19683 40000 phase 4 4 := by
  decide +kernel

/-- Entry chart (33161, −6, 1) along 1^7 to Q33161, the Q loop on 1,
and 0 then 1 into the head of `phase`. -/
def e0 : Edge := ⟨⟨33161,729,729,0⟩, ⟨33161,729,4054,0⟩, 8,9,1,3,6⟩
def e1 : Edge := ⟨⟨33161,729,4054,0⟩, ⟨33161,729,8068,0⟩, 8,9,1,3,1⟩
def e2 : Edge := ⟨⟨33161,729,8068,0⟩, ⟨33161,729,12766,0⟩, 8,9,1,3,3⟩
def e3 : Edge := ⟨⟨33161,729,12766,0⟩, ⟨33161,729,17869,0⟩, 8,9,1,3,1⟩
def e4 : Edge := ⟨⟨33161,729,17869,0⟩, ⟨33161,2187,23701,0⟩, 8,9,1,3,2⟩
def e5 : Edge := ⟨⟨33161,2187,23701,0⟩, ⟨33161,2187,28075,0⟩, 8,9,1,3,6⟩
def e6 : Edge := ⟨⟨33161,2187,28075,0⟩, ⟨33161,6561,32449,0⟩, 8,9,1,3,4⟩
def qLoop : Edge := ⟨⟨33161,6561,32449,0⟩, ⟨33161,6561,32449,0⟩, 8,9,1,3,6⟩
def qZero : Edge := ⟨⟨33161,6561,32449,0⟩, ⟨33161,2187,31311,0⟩, 8,9,0,3,7⟩
def qZeroOne : Edge := ⟨⟨33161,2187,31311,0⟩, ⟨33161,19683,39370,0⟩, 8,9,1,3,0⟩

theorem edges_valid : e0.valid ∧ e1.valid ∧ e2.valid ∧ e3.valid ∧ e4.valid ∧
    e5.valid ∧ e6.valid ∧ qLoop.valid ∧ qZero.valid ∧ qZeroOne.valid := by
  decide +kernel

/-- One packet edge along a stream. -/
theorem step_at {e : Edge} {x y k i : ℕ} {b v : ℕ → ℕ} (ev : e.valid)
    (hp : e.p = 8) (hu : e.u = 9) (hh : e.h = 3) (hb : e.b = b i)
    (hv : Stream x b v) (hy : e.src.atValue (v i) (shortcutStep^[k] y)) :
    e.dst.atValue (v (i+1)) (shortcutStep^[3+k] y) := by
  have hi : e.input (v i) (v (i+1)) := by
    unfold Edge.input
    rw [hp, hu, hb]
    exact hv.2 i
  have := Edge.advance ev hi hy
  rw [hh, ← iterate_add_apply] at this
  exact this

/-- 2^j·t − 1 takes j odd shortcut steps. -/
theorem iterate_pred (j : ℕ) : ∀ t, 0 < t → shortcutStep^[j] (2^j*t - 1) = 3^j*t - 1 := by
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have key : ∀ N, 0 < N → shortcutStep (2*N - 1) = 3*N - 1 := by
      intro N hN
      unfold shortcutStep
      rw [if_neg]
      · omega
      · rintro ⟨r, hr⟩
        omega
    rw [iterate_succ_apply, show 2^(j+1)*t = 2*(2^j*t) by ring,
      key (2^j*t) (Nat.mul_pos (by positivity) ht), show 3*(2^j*t) = 2^j*(3*t) by ring, ih (3*t) (by omega),
      show 3^j*(3*t) = 3^(j+1)*t by ring]

/-- The weighted price of the entry visitor: 28·y₀ < 27·m for n ≥ 9. -/
theorem entry_price {n w : ℕ} (hn : 9 ≤ n) (hw : 0 < w) :
    0 < 33161*2^(2*n-6)*w - 1 ∧
    28*(33161*2^(2*n-6)*w - 1) < 27*(2*8^n*w - 5) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 9 + j := ⟨n - 9, by omega⟩
  have e1 : 33161*2^(2*(9+j)-6)*w = 135827456*(4^j*w) := by
    rw [show 2*(9+j)-6 = 12 + 2*j by omega, pow_add, pow_mul, show (2:ℕ)^2 = 4 by norm_num]
    ring
  have e2 : 2*8^(9+j)*w = 268435456*(8^j*w) := by
    rw [pow_add]
    ring
  have le : 4^j*w ≤ 8^j*w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
  have pos : 0 < 4^j*w := Nat.mul_pos (by positivity) hw
  rw [e1, e2]
  generalize 4^j*w = X at le pos ⊢
  generalize 8^j*w = Y at le ⊢
  omega

/-- The entry visitor reaches chart (33161, −6, 1) at v = 9^n·w. -/
theorem entry_chart {n w : ℕ} (hn : 9 ≤ n) (hw : 0 < w) :
    (⟨33161,729,729,0⟩ : Chart).atValue (9^n*w)
      (shortcutStep^[2*n-6] (33161*2^(2*n-6)*w - 1)) := by
  rw [show 33161*2^(2*n-6)*w = 2^(2*n-6)*(33161*w) by ring,
    iterate_pred (2*n-6) (33161*w) (by omega)]
  have h3 : 729 * 3^(2*n-6) = 9^n := by
    obtain ⟨j, rfl⟩ : ∃ j, n = 9 + j := ⟨n - 9, by omega⟩
    rw [show 2*(9+j)-6 = 12 + 2*j by omega, pow_add, pow_add, pow_mul,
      show (3:ℕ)^2 = 9 by norm_num]
    ring
  have hX : 0 < 3^(2*n-6)*(33161*w) := Nat.mul_pos (by positivity) (by omega)
  have hm : 729 * (3^(2*n-6)*(33161*w)) = 33161*(9^n*w) := by
    rw [← h3]
    ring
  change 729 * (3^(2*n-6)*(33161*w) - 1) + 729 = 33161*(9^n*w) + 0
  generalize 3^(2*n-6)*(33161*w) = X at hX hm ⊢
  omega

/-- Entry row (33161, −6, 1) of n-fd33569b19, with r ≥ 5: after the
opening zeros (v₀ = 9^n·w, n ≥ 9) a first one-run of any length a ≥ 7,
an isolated zero, at least five ones, then runs (0^{≥4} 1^{≥4}). A smaller
start in the weighted order (28·y < 27·m, m = 2·8^n·w − 5) has an
unbounded orbit. -/
theorem long_first_run_descent {n w a : ℕ} {b v : ℕ → ℕ} (hw : 0 < w)
    (hn : 9 ≤ n) (ha : 7 ≤ a) (hv : Stream (9^n*w) b v)
    (hone : ∀ i < a, b i = 1) (hzero : b a = 0)
    (hfive : ∀ i < 5, b (a+1+i) = 1)
    (hr : Runs 4 4 (fun i => b (a+1+i))) :
    ∃ y, 0 < y ∧ 28*y < 27*(2*8^n*w - 5) ∧ HasUnboundedOrbit y := by
  obtain ⟨hpos, hprice⟩ := entry_price hn hw
  refine ⟨_, hpos, hprice, ?_⟩
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,vl,vz,vo⟩ := edges_valid
  have h0 : e0.src.atValue (v 0) (shortcutStep^[2*n-6] (33161*2^(2*n-6)*w - 1)) := by
    rw [hv.1]
    exact entry_chart hn hw
  have hb : ∀ i, i < a → (1 : ℕ) = b i := fun i hi => (hone i hi).symm
  have h1 := step_at v0 rfl rfl rfl (hb 0 (by omega)) hv h0
  have h2 := step_at (e := e1) v1 rfl rfl rfl (hb 1 (by omega)) hv h1
  have h3 := step_at (e := e2) v2 rfl rfl rfl (hb 2 (by omega)) hv h2
  have h4 := step_at (e := e3) v3 rfl rfl rfl (hb 3 (by omega)) hv h3
  have h5 := step_at (e := e4) v4 rfl rfl rfl (hb 4 (by omega)) hv h4
  have h6 := step_at (e := e5) v5 rfl rfl rfl (hb 5 (by omega)) hv h5
  have h7 := step_at (e := e6) v6 rfl rfl rfl (hb 6 (by omega)) hv h6
  have loop : ∀ j, 7 + j ≤ a → ∃ k, qLoop.src.atValue (v (7+j))
      (shortcutStep^[k] (33161*2^(2*n-6)*w - 1)) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨_, h7⟩
    | succ j ih =>
      intro hj
      obtain ⟨k, hk⟩ := ih (by omega)
      exact ⟨_, step_at vl rfl rfl rfl (hb (7+j) (by omega)) hv hk⟩
  obtain ⟨k, hk⟩ := loop (a-7) (by omega)
  rw [show 7 + (a-7) = a by omega] at hk
  have hz := step_at (e := qZero) (i := a) vz rfl rfl rfl hzero.symm hv hk
  have ho := step_at (e := qZeroOne) (i := a+1) vo rfl rfl rfl
    (hfive 0 (by omega)).symm hv hz
  have vpos : ∀ i, 0 < v i := by
    intro i
    induction i with
    | zero => rw [hv.1]; exact Nat.mul_pos (by positivity) hw
    | succ i ih =>
      have := hv.2 i
      omega
  apply visitorB (s₀ := ⟨⟨33161,19683,39370,0⟩, 1, 4⟩) (k := 3+(3+k))
    (b := fun i => b (a+1+i)) (v := fun i => v (a+1+i)) phase_closed
    (by decide) (vpos (a+1)) ⟨rfl, fun i => hv.2 (a+1+i)⟩ hr
  · exact (hfive 0 (by omega)).symm
  · intro j hj
    exact hfive (1+j) (by change j < 4 at hj; omega)
  · exact ho

end CollatzConjecture.SignedPacketPhase33161
