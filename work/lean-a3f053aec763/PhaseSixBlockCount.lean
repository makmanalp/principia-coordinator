import Collatz.Community.Ledger.PhaseSixPairedParity

/-!
# Exponential phase-six coverage by paired parity choices: the block rule and its count

Formalizes the tree argument of note n-aa66181ce1 (@ryansandford) for the block
`(f,v) = (65,19)`, `d = 84`, `w = 103`, on top of the orbit layer
`PhaseSixPairedParity` (landed for the same part).

Generic layer: two parity oracles `lo uo : ℕ → ℕ → Bool` ("lower/upper arm odd at
step `i` for cofactor quotient `m`") that are prefix-determined (`Prefix`: step `i`
only sees `m mod 2^(i+1)`) and flip with the next bit (`Flip`). The block rule:
step `i` is allowed iff `i % 84 < 65` and the lower arm is odd, or `i % 84 ≥ 65`
and not (lower even, upper odd); an optional step with equal parities is a binary
split. Score `S = n + oL - oU`. `Covered m` says the actual path of `m` follows the
rule up to the first block `b` with `h ≤ 103 b` and `h ≤ S + H`.

Main results:
* `run_inv`: on an allowed path, `oU ≤ oL` (so `S ≥ n`) and `wt n ≤ S + splits`,
  with `wt (84 b) = 103 b` (`wt_block`), i.e. `S ≥ 103 b - e` at block ends.
* `covered_count`: for `600 ≤ H < h`, at least `2^(19h/103 - 105)` multiples of 9
  in the cofactor band `2^(h-17) ≤ m < 2^(h-16)` are `Covered`. The proof is the
  prefix-free choice tree of the note, done as a direct induction on nodes
  `(n, r mod 2^n)`: leaves use `PhaseSixPairedParity.class_count`, splits halve the
  weight.
* `phase_six_count`: the same for the actual odd-slope affine arms
  `cL + sL*m`, `cU + sU*m` under `shortcutStep` (`armOdd`), and
  `oL_arm`: the lower odd count is the ledger-style `oddCount`.
-/

namespace CollatzConjecture.PhaseSixBlockCount

open Function

/-- Number of `i < n` with `f i`. -/
def cnt (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt f n + if f n then 1 else 0

theorem cnt_succ (f : ℕ → Bool) (n : ℕ) :
    cnt f (n + 1) = cnt f n + if f n then 1 else 0 := rfl

theorem cnt_mono (f : ℕ → Bool) {m : ℕ} : ∀ {n : ℕ}, m ≤ n → cnt f m ≤ cnt f n := by
  intro n
  induction n with
  | zero => intro h; rw [Nat.le_zero.mp h]
  | succ n ih =>
    intro h
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have := ih (by omega)
      rw [cnt_succ]
      omega
    · rw [show m = n + 1 by omega]

theorem cnt_congr {f g : ℕ → Bool} : ∀ {n : ℕ}, (∀ i < n, f i = g i) → cnt f n = cnt g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [cnt_succ, cnt_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Weight of the first `n` steps: 1 at a forced step, 2 at an optional step. -/
def wt : ℕ → ℕ
  | 0 => 0
  | n + 1 => wt n + if 65 ≤ n % 84 then 2 else 1

theorem wt_succ (n : ℕ) : wt (n + 1) = wt n + if 65 ≤ n % 84 then 2 else 1 := rfl

theorem wt_add (b : ℕ) : ∀ j, wt (84 * b + j) = wt (84 * b) + wt j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hm : (84 * b + j) % 84 = j % 84 := by omega
    rw [show 84 * b + (j + 1) = (84 * b + j) + 1 by ring, wt_succ, wt_succ, hm, ih]
    ring

theorem wt_84 : wt 84 = 103 := by decide

theorem wt_block : ∀ b, wt (84 * b) = 103 * b := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show 84 * (b + 1) = 84 * b + 84 by ring, wt_add, ih, wt_84]
    ring

section Defs

variable (lo uo : ℕ → ℕ → Bool) (h H : ℕ)

/-- Prefix determinacy of a parity oracle. -/
def Prefix (f : ℕ → ℕ → Bool) : Prop := ∀ i m, f i m = f i (m % 2 ^ (i + 1))

/-- The parity at step `n` flips with bit `n` of the quotient. -/
def Flip (f : ℕ → ℕ → Bool) : Prop := ∀ n r, r < 2 ^ n → f n (r + 2 ^ n) = !f n r

/-- The `(65,19)` block rule at step `i`. -/
def allowed (i m : ℕ) : Bool := if 65 ≤ i % 84 then (lo i m || !uo i m) else lo i m

/-- Binary split: an optional step with equal parities. -/
def isSplit (i m : ℕ) : Bool := if 65 ≤ i % 84 then (lo i m == uo i m) else false

def oL (n m : ℕ) : ℕ := cnt (fun i => lo i m) n
def oU (n m : ℕ) : ℕ := cnt (fun i => uo i m) n
def splits (n m : ℕ) : ℕ := cnt (fun i => isSplit lo uo i m) n

/-- Score `S = n + oL - oU`. -/
def score (n m : ℕ) : ℕ := n + oL lo n m - oU uo n m

/-- The first `n` steps of the path of `m` follow the block rule. -/
def Run (n m : ℕ) : Prop := ∀ i < n, allowed lo uo i m = true

/-- Stopping test at block `b`: `h ≤ 103 b` and `h ≤ S + H`. -/
def Stop (b m : ℕ) : Prop := h ≤ 103 * b ∧ h ≤ score lo uo (84 * b) m + H

/-- The new Covered predicate: the actual path of `m` follows the block rule up to
the first stopping block. -/
def Covered (m : ℕ) : Prop :=
  ∃ b, Run lo uo (84 * b) m ∧ Stop lo uo h H b m ∧ ∀ b' < b, ¬ Stop lo uo h H b' m

open Classical in
/-- Covered multiples of 9 in the band, in the class `m ≡ r mod 2^n`. -/
noncomputable def T (n r : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (h - 17)) (2 ^ (h - 16))).filter
    (fun m => m % 2 ^ n = r ∧ m % 9 = 0 ∧ Covered lo uo h H m)

theorem oL_succ (n m : ℕ) : oL lo (n + 1) m = oL lo n m + if lo n m then 1 else 0 := rfl
theorem oU_succ (n m : ℕ) : oU uo (n + 1) m = oU uo n m + if uo n m then 1 else 0 := rfl
theorem splits_succ (n m : ℕ) :
    splits lo uo (n + 1) m = splits lo uo n m + if isSplit lo uo n m then 1 else 0 := rfl

/-- Score invariants on an allowed path: `oU ≤ oL` and `wt n + oU ≤ n + oL + splits`. -/
theorem run_inv (m : ℕ) : ∀ n, Run lo uo n m →
    oU uo n m ≤ oL lo n m ∧ wt n + oU uo n m ≤ n + oL lo n m + splits lo uo n m := by
  intro n
  induction n with
  | zero => intro _; simp [oU, oL, splits, cnt, wt]
  | succ n ih =>
    intro hr
    obtain ⟨h1, h2⟩ := ih (fun i hi => hr i (by omega))
    have ha := hr n (by omega)
    rw [oU_succ, oL_succ, splits_succ, wt_succ]
    rw [allowed] at ha
    rw [isSplit]
    by_cases ho : 65 ≤ n % 84
    · simp only [ho, ↓reduceIte] at ha ⊢
      generalize lo n m = x at ha ⊢
      generalize uo n m = y at ha ⊢
      cases x <;> cases y <;> simp at ha ⊢ <;> omega
    · simp only [ho, ↓reduceIte] at ha ⊢
      generalize lo n m = x at ha ⊢
      generalize uo n m = y at ha ⊢
      cases x <;> cases y <;> simp at ha ⊢ <;> omega

end Defs

section Count

variable {lo uo : ℕ → ℕ → Bool} {h H : ℕ}

theorem pre_eq (f : ℕ → ℕ → Bool) (hpre : Prefix f) {n m r i : ℕ}
    (hm : m % 2 ^ n = r) (hi : i < n) : f i m = f i r := by
  rw [hpre i m, hpre i r, ← hm, Nat.mod_mod_of_dvd m (pow_dvd_pow 2 (by omega : i + 1 ≤ n))]

theorem allowed_eq (hL : Prefix lo) (hU : Prefix uo) {n m r i : ℕ}
    (hm : m % 2 ^ n = r) (hi : i < n) : allowed lo uo i m = allowed lo uo i r := by
  rw [allowed, allowed, pre_eq lo hL hm hi, pre_eq uo hU hm hi]

theorem isSplit_eq (hL : Prefix lo) (hU : Prefix uo) {n m r i : ℕ}
    (hm : m % 2 ^ n = r) (hi : i < n) : isSplit lo uo i m = isSplit lo uo i r := by
  rw [isSplit, isSplit, pre_eq lo hL hm hi, pre_eq uo hU hm hi]

theorem splits_eq (hL : Prefix lo) (hU : Prefix uo) {n m r k : ℕ}
    (hm : m % 2 ^ n = r) (hk : k ≤ n) : splits lo uo k m = splits lo uo k r :=
  cnt_congr (fun i hi => isSplit_eq hL hU hm (by omega))

theorem score_eq (hL : Prefix lo) (hU : Prefix uo) {n m r k : ℕ}
    (hm : m % 2 ^ n = r) (hk : k ≤ n) : score lo uo k m = score lo uo k r := by
  have e1 : oL lo k m = oL lo k r := cnt_congr (fun i hi => pre_eq lo hL hm (by omega))
  have e2 : oU uo k m = oU uo k r := cnt_congr (fun i hi => pre_eq uo hU hm (by omega))
  rw [score, score, e1, e2]

theorem run_iff (hL : Prefix lo) (hU : Prefix uo) {n m r k : ℕ}
    (hm : m % 2 ^ n = r) (hk : k ≤ n) : Run lo uo k m ↔ Run lo uo k r := by
  constructor
  · intro hr i hi; rw [← allowed_eq hL hU hm (by omega)]; exact hr i hi
  · intro hr i hi; rw [allowed_eq hL hU hm (by omega)]; exact hr i hi

theorem stop_iff (hL : Prefix lo) (hU : Prefix uo) {n m r b : ℕ}
    (hm : m % 2 ^ n = r) (hk : 84 * b ≤ n) : Stop lo uo h H b m ↔ Stop lo uo h H b r := by
  rw [Stop, Stop, score_eq hL hU hm hk]

theorem mod_child {n m c r : ℕ} (hc : m % 2 ^ (n + 1) = c) (hcr : c % 2 ^ n = r) :
    m % 2 ^ n = r := by
  rw [← Nat.mod_mod_of_dvd m (pow_dvd_pow 2 (Nat.le_succ n)), hc, hcr]

theorem two_pow_le (x : ℕ) : 2 ^ x ≤ 2 * 2 ^ (x - 1) := by
  cases x with
  | zero => norm_num
  | succ x => rw [Nat.add_sub_cancel, pow_succ]; omega

/-- A stopping node: every multiple of 9 in its class is covered, and the class has
enough of them. -/
theorem leaf (hL : Prefix lo) (hU : Prefix uo) (hH : 600 ≤ H) (hh : H < h)
    {n r : ℕ} (hr : r < 2 ^ n) (hrun : Run lo uo n r)
    (hlive : ∀ b, 84 * b < n → ¬ Stop lo uo h H b r)
    (hn : n % 84 = 0) (hstop : Stop lo uo h H (n / 84) r) :
    2 ^ (19 * h / 103 - 105 - splits lo uo n r) ≤ (T lo uo h H n r).card := by
  obtain ⟨b, rfl⟩ : ∃ b, n = 84 * b := ⟨n / 84, by omega⟩
  have hb : 84 * b / 84 = b := by omega
  rw [hb] at hstop
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := hstop.1; omega⟩
  have hprev := hlive b' (by omega)
  have inv := run_inv lo uo r (84 * b') (fun i hi => hrun i (by omega))
  have hwt := wt_block b'
  have hsc : score lo uo (84 * b') r = 84 * b' + oL lo (84 * b') r - oU uo (84 * b') r := rfl
  have hspl : splits lo uo (84 * b') r ≤ splits lo uo (84 * (b' + 1)) r :=
    cnt_mono _ (by omega)
  have key : 84 * (b' + 1) + 21 ≤ h ∧
      19 * h / 103 - 105 - splits lo uo (84 * (b' + 1)) r ≤ h - 21 - 84 * (b' + 1) := by
    have h1 := hstop.1
    by_cases hc : h ≤ 103 * b'
    · have : ¬ h ≤ score lo uo (84 * b') r + H := fun hs => hprev ⟨hc, hs⟩
      omega
    · omega
  have hcls := PhaseSixPairedParity.class_count h (84 * (b' + 1)) r key.1 hr
  calc 2 ^ (19 * h / 103 - 105 - splits lo uo (84 * (b' + 1)) r)
        ≤ 2 ^ (h - 21 - 84 * (b' + 1)) := Nat.pow_le_pow_right (by norm_num) key.2
    _ ≤ _ := hcls
    _ ≤ (T lo uo h H (84 * (b' + 1)) r).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [T, Finset.mem_filter] at hm ⊢
        obtain ⟨hmI, hmr, hm9⟩ := hm
        refine ⟨hmI, hmr, hm9, b' + 1, ?_, ?_, ?_⟩
        · exact (run_iff hL hU hmr le_rfl).mpr hrun
        · exact (stop_iff hL hU hmr le_rfl).mpr hstop
        · intro c hc
          rw [stop_iff hL hU hmr (by omega)]
          exact hlive c (by omega)

/-- The choice tree, as an induction on live nodes `(n, r mod 2^n)`: a live node
with `e` binary splits so far carries at least `2^(19h/103 - 105 - e)` covered
multiples of 9 in its class. -/
theorem node (hL : Prefix lo) (hU : Prefix uo) (fL : Flip lo) (fU : Flip uo)
    (hH : 600 ≤ H) (hh : H < h) :
    ∀ k n r, n + k = 84 * h → r < 2 ^ n → Run lo uo n r →
      (∀ b, 84 * b < n → ¬ Stop lo uo h H b r) →
      2 ^ (19 * h / 103 - 105 - splits lo uo n r) ≤ (T lo uo h H n r).card := by
  intro k
  induction k with
  | zero =>
    intro n r hk hr hrun hlive
    refine leaf hL hU hH hh hr hrun hlive (by omega) ?_
    have inv := run_inv lo uo r n hrun
    have e : n / 84 = h := by omega
    rw [e]
    refine ⟨by omega, ?_⟩
    have e2 : 84 * h = n := by omega
    rw [e2, score]
    omega
  | succ k ih =>
    intro n r hk hr hrun hlive
    by_cases hA : n % 84 = 0 ∧ Stop lo uo h H (n / 84) r
    · exact leaf hL hU hH hh hr hrun hlive hA.1 hA.2
    have childLive : ∀ c, c % 2 ^ n = r → ∀ b, 84 * b < n + 1 → ¬ Stop lo uo h H b c := by
      intro c hc b hb hs
      rw [stop_iff hL hU hc (by omega)] at hs
      rcases Nat.lt_or_ge (84 * b) n with hlt | hge
      · exact hlive b hlt hs
      · have hbn : n / 84 = b := by omega
        exact hA ⟨by omega, by rw [hbn]; exact hs⟩
    have childRun : ∀ c, c % 2 ^ n = r → allowed lo uo n c = true → Run lo uo (n + 1) c := by
      intro c hc ha i hi
      rcases Nat.lt_or_ge i n with hlt | hge
      · rw [allowed_eq hL hU hc hlt]; exact hrun i hlt
      · rw [show i = n by omega]; exact ha
    have childSub : ∀ c, c % 2 ^ n = r → T lo uo h H (n + 1) c ⊆ T lo uo h H n r := by
      intro c hc m hm
      simp only [T, Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, mod_child hm.2.1 hc, hm.2.2⟩
    have childSplits : ∀ c, c % 2 ^ n = r →
        splits lo uo (n + 1) c = splits lo uo n r + if isSplit lo uo n c then 1 else 0 := by
      intro c hc
      rw [splits_succ, splits_eq hL hU hc le_rfl]
    have ihc : ∀ c, c % 2 ^ n = r → c < 2 ^ (n + 1) → allowed lo uo n c = true →
        2 ^ (19 * h / 103 - 105 - splits lo uo (n + 1) c) ≤ (T lo uo h H (n + 1) c).card :=
      fun c hc hlt ha => ih (n + 1) c (by omega) hlt (childRun c hc ha) (childLive c hc)
    have hr0 : r % 2 ^ n = r := Nat.mod_eq_of_lt hr
    have hr1 : (r + 2 ^ n) % 2 ^ n = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hlt0 : r < 2 ^ (n + 1) := by rw [pow_succ]; omega
    have hlt1 : r + 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
    have fl := fL n r hr
    have fu := fU n r hr
    have single : ∀ c, c % 2 ^ n = r → c < 2 ^ (n + 1) → allowed lo uo n c = true →
        isSplit lo uo n c = false →
        2 ^ (19 * h / 103 - 105 - splits lo uo n r) ≤ (T lo uo h H n r).card := by
      intro c hc hlt ha hs
      have := ihc c hc hlt ha
      rw [childSplits c hc, hs] at this
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at this
      exact this.trans (Finset.card_le_card (childSub c hc))
    by_cases ho : 65 ≤ n % 84
    · by_cases heq : lo n r = uo n r
      · have a0 : allowed lo uo n r = true := by
          rw [allowed, if_pos ho, heq]; cases uo n r <;> rfl
        have a1 : allowed lo uo n (r + 2 ^ n) = true := by
          rw [allowed, if_pos ho, fl, fu, heq]; cases uo n r <;> rfl
        have s0 : isSplit lo uo n r = true := by
          rw [isSplit, if_pos ho, heq]; cases uo n r <;> rfl
        have s1 : isSplit lo uo n (r + 2 ^ n) = true := by
          rw [isSplit, if_pos ho, fl, fu, heq]; cases uo n r <;> rfl
        have i0 := ihc r hr0 hlt0 a0
        have i1 := ihc (r + 2 ^ n) hr1 hlt1 a1
        rw [childSplits r hr0, s0, if_pos rfl] at i0
        rw [childSplits _ hr1, s1, if_pos rfl] at i1
        have ex : 19 * h / 103 - 105 - (splits lo uo n r + 1) =
            (19 * h / 103 - 105 - splits lo uo n r) - 1 := by omega
        rw [ex] at i0 i1
        have hdisj : Disjoint (T lo uo h H (n + 1) r) (T lo uo h H (n + 1) (r + 2 ^ n)) := by
          rw [Finset.disjoint_left]
          intro m hm0 hm1
          simp only [T, Finset.mem_filter] at hm0 hm1
          have e := hm0.2.1.symm.trans hm1.2.1
          have h2 : 0 < 2 ^ n := by positivity
          omega
        have hsub := Finset.card_le_card (Finset.union_subset (childSub r hr0) (childSub _ hr1))
        have hcu := Finset.card_union_add_card_inter (T lo uo h H (n + 1) r)
          (T lo uo h H (n + 1) (r + 2 ^ n))
        have hi0 : (T lo uo h H (n + 1) r ∩ T lo uo h H (n + 1) (r + 2 ^ n)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
        have hp := two_pow_le (19 * h / 103 - 105 - splits lo uo n r)
        omega
      · rcases Bool.eq_false_or_eq_true (lo n r) with hl | hl
        · have hu : uo n r = false := by
            revert heq; rw [hl]; cases uo n r <;> simp
          exact single r hr0 hlt0 (by simp [allowed, ho, hl, hu]) (by simp [isSplit, ho, hl, hu])
        · have hu : uo n r = true := by
            revert heq; rw [hl]; cases uo n r <;> simp
          exact single (r + 2 ^ n) hr1 hlt1 (by simp [allowed, ho, fl, fu, hl, hu])
            (by simp [isSplit, ho, fl, fu, hl, hu])
    · rcases Bool.eq_false_or_eq_true (lo n r) with hl | hl
      · exact single r hr0 hlt0 (by simp [allowed, ho, hl]) (by simp [isSplit, ho])
      · exact single (r + 2 ^ n) hr1 hlt1 (by simp [allowed, ho, fl, hl]) (by simp [isSplit, ho])

open Classical in
/-- **Exact disjoint count** (n-aa66181ce1, block `(65,19)`): for `600 ≤ H < h`, at
least `2^(19h/103 - 105)` multiples of 9 in the band `2^(h-17) ≤ m < 2^(h-16)` are
`Covered`. -/
theorem covered_count (hL : Prefix lo) (hU : Prefix uo) (fL : Flip lo) (fU : Flip uo)
    (hH : 600 ≤ H) (hh : H < h) :
    2 ^ (19 * h / 103 - 105) ≤ ((Finset.Ico (2 ^ (h - 17)) (2 ^ (h - 16))).filter
      (fun m => m % 9 = 0 ∧ Covered lo uo h H m)).card := by
  have := node hL hU fL fU hH hh (84 * h) 0 0 (by omega) (by simp)
    (fun i hi => absurd hi (by omega)) (fun b hb => absurd hb (by omega))
  have e0 : splits lo uo 0 0 = 0 := rfl
  rw [e0, Nat.sub_zero] at this
  refine this.trans (Finset.card_le_card ?_)
  intro m hm
  simp only [T, Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, hm.2.2⟩

end Count

section Arms

/-- The arm `c + s*m` is odd after `i` shortcut steps. -/
def armOdd (c s : ℕ) (i m : ℕ) : Bool := !decide (Even (shortcutStep^[i] (c + s * m)))

theorem arm_prefix (c s : ℕ) : Prefix (armOdd c s) := by
  intro i m
  have e := PhaseSixPairedParity.parity_prefix i c s (m % 2 ^ (i + 1)) (m / 2 ^ (i + 1))
  rw [Nat.mod_add_div] at e
  unfold armOdd
  exact congrArg (fun x => !x) (decide_eq_decide.mpr e)

theorem arm_flip (c s : ℕ) (hs : Odd s) : Flip (armOdd c s) := by
  intro n r _
  have e := PhaseSixPairedParity.parity_iterate n (c + s * r) s 1 hs
  rw [mul_one] at e
  have e2 : c + s * (r + 2 ^ n) = c + s * r + 2 ^ n * s := by ring
  have h1 : ¬ Even 1 := by decide
  unfold armOdd
  rw [e2]
  by_cases hY : Even (shortcutStep^[n] (c + s * r))
  · have hX : ¬ Even (shortcutStep^[n] (c + s * r + 2 ^ n * s)) :=
      fun hx => h1 ((e.mp hx).mp hY)
    simp [hX, hY]
  · have hX : Even (shortcutStep^[n] (c + s * r + 2 ^ n * s)) :=
      e.mpr ⟨fun hy => absurd hy hY, fun h => absurd h h1⟩
    simp [hX, hY]

theorem oddCount_succ' : ∀ n x, PhaseSixPairedParity.oddCount (n + 1) x =
    PhaseSixPairedParity.oddCount n x + if Even (shortcutStep^[n] x) then 0 else 1 := by
  intro n
  induction n with
  | zero => intro x; by_cases hx : Even x <;> simp [PhaseSixPairedParity.oddCount, hx]
  | succ n ih =>
    intro x
    rw [show PhaseSixPairedParity.oddCount (n + 1 + 1) x =
        PhaseSixPairedParity.oddCount (n + 1) (shortcutStep x) +
          (if Even x then 0 else 1) from rfl, ih,
      show PhaseSixPairedParity.oddCount (n + 1) x =
        PhaseSixPairedParity.oddCount n (shortcutStep x) +
          (if Even x then 0 else 1) from rfl, iterate_succ_apply]
    ring

/-- The lower odd count of the block rule is the ledger-style odd count of the arm. -/
theorem oL_arm (c s m : ℕ) : ∀ n, oL (armOdd c s) n m =
    PhaseSixPairedParity.oddCount n (c + s * m) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oL_succ, ih, oddCount_succ']
    by_cases hy : Even (shortcutStep^[n] (c + s * m)) <;> simp [armOdd, hy]

open Classical in
/-- The count for the actual phase-six arms `L(m) = cL + sL*m`, `U(m) = cU + sU*m`
with odd slopes (n-aa66181ce1: `sL = 3^(a-4+p)`, `sU = 3^(7g+6+q)`, clock `a+17`). -/
theorem phase_six_count (cL sL cU sU h H : ℕ) (hsL : Odd sL) (hsU : Odd sU)
    (hH : 600 ≤ H) (hh : H < h) :
    2 ^ (19 * h / 103 - 105) ≤ ((Finset.Ico (2 ^ (h - 17)) (2 ^ (h - 16))).filter
      (fun m => m % 9 = 0 ∧ Covered (armOdd cL sL) (armOdd cU sU) h H m)).card :=
  covered_count (arm_prefix cL sL) (arm_prefix cU sU) (arm_flip cL sL hsL)
    (arm_flip cU sU hsU) hH hh

end Arms

#print axioms run_inv
#print axioms wt_block
#print axioms covered_count
#print axioms phase_six_count
#print axioms oL_arm

end CollatzConjecture.PhaseSixBlockCount
