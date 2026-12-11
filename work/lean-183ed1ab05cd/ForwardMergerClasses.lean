import Collatz.Community.Ledger.DirectedFourUpResidualCombined
import Collatz.Community.Ledger.LowerArmOfMerged
import Mathlib

/-!
# The directed rule `Forward` on whole classes where its two arms merge

`DirectedFourTowerGap.Forward P` is `∀ u > 0, P (4u-1) → P (64u-1)`: no parent, no clock and
no budget, one direction only. For the actual label `ReachesOne` it is the one statement left
by the directed-gap-four line: `DirectedFourUpResidualCombined.collatz_iff_directed_up_both`
gives Collatz ⇔ `Forward ReachesOne ∧ UpResidualBoth ReachesOne`. Once mali's two-step mod
`3^9` cover (`DirectedFourTwoStepCert` and its data files, n-6ebb03ba03) is assembled, the
upward residual is empty and Collatz ⇔ `Forward ReachesOne`, via
`OneFamilyReduction.collatz_iff_profile214`. That is the route to `noDivergentOrbit` and
`noNontrivialCycle` this file serves.

This file proves `Forward` unconditionally, in both directions, for every shortcut-invariant
`P`, on explicit infinite families of `u`:

* `forward_iff_of_hub`: the two forced odd steps of `LowerArmOfMerged.two_step` send `4u-1` to
  `9u-1` and `64u-1 = 4(16u)-1` to `144u-1`, and `16u` halves to `u`. So the comparisons
  `P u ↔ P (9u-1)` and `P (16u) ↔ P (144u-1)` (the comparison `B ↔ 9B-1` at `B = u` and at
  `B = 16u`) give `P (4u-1) ↔ P (64u-1)`. `forward_iff_of_merged`: in particular
  `LowerArmOfMerged.Merged b u ∧ Merged b' (16u)` gives `Forward` at `u`.
* `FCert`: a same-time affine merger `T^(e+2)(4u₀-1) = T^(e+6)(64u₀-1)` with equal shortcut
  slopes holds on the whole class `u ≡ u₀ (mod 2^e)` (by `shortcutIterate_add_pow`), so
  `Forward` holds there in both directions.
* `certs`: the 392 minimal such classes with `e ≤ 18` (none exists with `e ≤ 13`). They are
  kernel-checked. Their union has 2-adic density about `0.30 %` (computed, not proved here).
* `forward_iff_off`, `collatz_iff_off_up_both`: `Forward` only needs to be checked off the
  certified classes.

What stays open: `Forward ReachesOne` off these classes. Computation suggests the same-time
mergers keep adding density slowly with depth (about 0.1 % per level near `e = 20`). No finite
list of such classes covers every `u`: on the class `u ≡ 0 (mod 2^e)` the two arms run `e+2`
(resp. `e+6`) odd steps to `3^(e+2)w-1 ≠ 3^(e+6)w-1`, so it is never a merger class. In
particular the multiples of `2^18` are not covered by `certs`.
-/

namespace CollatzConjecture.ForwardMergerClasses

open DirectedFourTowerGap (Forward)

private theorem halve (n : ℕ) : shortcutStep (2*n) = n := by
  unfold shortcutStep
  rw [if_pos (even_two_mul n)]
  omega

private theorem four_halvings (u : ℕ) : shortcutStep^[4] (16*u) = u := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show 16*u = 2*(2*(2*(2*u))) by ring, halve, halve, halve, halve]

/-- **Hub lemma.** The comparisons `B ↔ 9B-1` at `B = u` and `B = 16u` give the directed
rule at `u`, in both directions. -/
theorem forward_iff_of_hub {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (hu : 0 < u) (low : P u ↔ P (9*u-1)) (high : P (16*u) ↔ P (9*(16*u)-1)) :
    P (4*u-1) ↔ P (64*u-1) := by
  have label := OneFamilyChainEndToEnd.label_iterate inv
  have a : P (4*u-1) ↔ P (9*u-1) := by
    have h := label 2 (4*u-1)
    rwa [LowerArmOfMerged.two_step hu] at h
  have b : P (64*u-1) ↔ P (9*(16*u)-1) := by
    have h := label 2 (4*(16*u)-1)
    rw [LowerArmOfMerged.two_step (by omega)] at h
    rwa [show 4*(16*u)-1 = 64*u-1 by omega] at h
  have c : P (16*u) ↔ P u := by
    have h := label 4 (16*u)
    rwa [four_halvings] at h
  exact a.trans (low.symm.trans (c.symm.trans (high.trans b.symm)))

/-- A merger of `B` and `9B-1` gives the comparison `P B ↔ P (9B-1)`. -/
theorem q_of_merged {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b B : ℕ}
    (m : LowerArmOfMerged.Merged b B) : P B ↔ P (9*B-1) := by
  obtain ⟨J, _, hJ⟩ := m
  have label := OneFamilyChainEndToEnd.label_iterate inv
  exact (label J B).trans (hJ ▸ (label J (9*B-1)).symm)

/-- `lower_of_merged`'s merger predicate at `u` and at `16u` gives `Forward` at `u`. -/
theorem forward_iff_of_merged {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b b' u : ℕ} (hu : 0 < u) (m1 : LowerArmOfMerged.Merged b u)
    (m2 : LowerArmOfMerged.Merged b' (16*u)) : P (4*u-1) ↔ P (64*u-1) :=
  forward_iff_of_hub inv hu (q_of_merged inv m1) (q_of_merged inv m2)

/-- A same-time merger of the two arms `4u-1` and `64u-1` on the class `u ≡ u0 (mod 2^e)`. -/
structure FCert where
  u0 : ℕ
  e : ℕ

def FCert.Valid (C : FCert) : Prop :=
  0 < C.u0 ∧ C.u0 < 2^C.e ∧
  shortcutStep^[C.e+2] (4*C.u0-1) = shortcutStep^[C.e+6] (64*C.u0-1) ∧
  shortcutSlope (C.e+2) (4*C.u0-1) = shortcutSlope (C.e+6) (64*C.u0-1)

instance (C : FCert) : Decidable C.Valid := by
  unfold FCert.Valid
  infer_instance

/-- **`Forward` on a whole certified class**, in both directions. -/
theorem FCert.forward_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (C : FCert) (hv : C.Valid) (t : ℕ) :
    P (4*(C.u0+2^C.e*t)-1) ↔ P (64*(C.u0+2^C.e*t)-1) := by
  obtain ⟨hpos, _, hit, hslope⟩ := hv
  have label := OneFamilyChainEndToEnd.label_iterate inv
  have p2 : 2^(C.e+2)*t = 4*(2^C.e*t) := by rw [pow_add]; ring
  have p6 : 2^(C.e+6)*t = 64*(2^C.e*t) := by rw [pow_add]; ring
  have ey : 4*(C.u0+2^C.e*t)-1 = (4*C.u0-1) + 2^(C.e+2)*t := by rw [p2]; omega
  have ez : 64*(C.u0+2^C.e*t)-1 = (64*C.u0-1) + 2^(C.e+6)*t := by rw [p6]; omega
  have meet : shortcutStep^[C.e+2] (4*(C.u0+2^C.e*t)-1)
      = shortcutStep^[C.e+6] (64*(C.u0+2^C.e*t)-1) := by
    rw [ey, ez, shortcutIterate_add_pow, shortcutIterate_add_pow, hit, hslope]
  exact (label (C.e+2) _).trans (meet ▸ (label (C.e+6) _).symm)

/-- `u` lies in one of the listed classes. -/
def Covered (cs : List FCert) (u : ℕ) : Prop := ∃ C ∈ cs, u % 2^C.e = C.u0

theorem forward_iff_of_covered {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cs : List FCert} (valid : ∀ C ∈ cs, C.Valid) {u : ℕ} (cov : Covered cs u) :
    P (4*u-1) ↔ P (64*u-1) := by
  obtain ⟨C, mem, hu⟩ := cov
  have e : u = C.u0 + 2^C.e*(u / 2^C.e) := by
    rw [← hu]; exact (Nat.mod_add_div u (2^C.e)).symm
  rw [e]
  exact C.forward_iff inv (valid C mem) _

/-- The directed rule off the certified classes. -/
def ForwardOff (cs : List FCert) (P : ℕ → Prop) : Prop :=
  ∀ u : ℕ, 0 < u → ¬ Covered cs u → P (4*u-1) → P (64*u-1)

theorem forward_iff_off {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {cs : List FCert} (valid : ∀ C ∈ cs, C.Valid) : Forward P ↔ ForwardOff cs P := by
  constructor
  · intro fwd u hu _ h
    exact fwd u hu h
  · intro off u hu h
    by_cases cov : Covered cs u
    · exact (forward_iff_of_covered inv valid cov).mp h
    · exact off u hu cov h

theorem valid_append {l1 l2 : List FCert} (h1 : ∀ C ∈ l1, C.Valid)
    (h2 : ∀ C ∈ l2, C.Valid) : ∀ C ∈ l1 ++ l2, C.Valid :=
  fun C h => (List.mem_append.mp h).elim (h1 C) (h2 C)

def certs0 : List FCert := [
  ⟨1105,14⟩, ⟨3911,14⟩, ⟨11291,14⟩, ⟨11733,14⟩, ⟨15721,14⟩, ⟨16163,14⟩, ⟨5201,15⟩, ⟨7637,15⟩,
  ⟨7822,15⟩, ⟨13530,15⟩, ⟨18450,15⟩, ⟨20259,15⟩, ⟨21698,15⟩, ⟨22582,15⟩, ⟨23579,15⟩, ⟨24391,15⟩,
  ⟨28009,15⟩, ⟨31337,15⟩, ⟨32291,15⟩, ⟨32326,15⟩, ⟨3241,16⟩, ⟨9020,16⟩, ⟨12067,16⟩, ⟨12300,16⟩,
  ⟨12987,16⟩, ⟨13506,16⟩, ⟨15829,16⟩, ⟨27060,16⟩, ⟨29777,16⟩, ⟨31771,16⟩, ⟨36201,16⟩, ⟨36900,16⟩,
  ⟨38106,16⟩, ⟨38691,16⟩, ⟨38761,16⟩, ⟨38961,16⟩, ⟨39529,16⟩, ⟨40518,16⟩, ⟨43396,16⟩, ⟨44771,16⟩]

theorem certs0_valid : ∀ C ∈ certs0, C.Valid := by decide +kernel

def certs1 : List FCert := [
  ⟨46549,16⟩, ⟨47158,16⟩, ⟨48782,16⟩, ⟨48967,16⟩, ⟨50537,16⟩, ⟨56401,16⟩, ⟨56611,16⟩, ⟨56867,16⟩,
  ⟨58156,16⟩, ⟨59207,16⟩, ⟨59410,16⟩, ⟨59581,16⟩, ⟨62491,16⟩, ⟨63551,16⟩, ⟨64582,16⟩, ⟨65218,16⟩,
  ⟨283,17⟩, ⟨849,17⟩, ⟨1385,17⟩, ⟨3619,17⟩, ⟨4123,17⟩, ⟨4265,17⟩, ⟨7357,17⟩, ⟨7961,17⟩,
  ⟨8200,17⟩, ⟨8658,17⟩, ⟨9004,17⟩, ⟨10429,17⟩, ⟨10857,17⟩, ⟨12369,17⟩, ⟨12999,17⟩, ⟨13339,17⟩,
  ⟨15387,17⟩, ⟨18040,17⟩, ⟨19579,17⟩, ⟨19817,17⟩, ⟨22577,17⟩, ⟨24134,17⟩, ⟨24600,17⟩, ⟨25404,17⟩]

theorem certs1_valid : ∀ C ∈ certs1, C.Valid := by decide +kernel

def certs2 : List FCert := [
  ⟨25794,17⟩, ⟨25974,17⟩, ⟨27012,17⟩, ⟨30207,17⟩, ⟨38471,17⟩, ⟨38997,17⟩, ⟨39751,17⟩, ⟨40017,17⟩,
  ⟨42823,17⟩, ⟨46143,17⟩, ⟨46161,17⟩, ⟨47167,17⟩, ⟨49704,17⟩, ⟨53609,17⟩, ⟨55145,17⟩, ⟨57565,17⟩,
  ⟨58737,17⟩, ⟨62033,17⟩, ⟨62879,17⟩, ⟨63542,17⟩, ⟨73251,17⟩, ⟨73538,17⟩, ⟨76212,17⟩, ⟨77382,17⟩,
  ⟨78087,17⟩, ⟨78115,17⟩, ⟨78559,17⟩, ⟨81602,17⟩, ⟨81771,17⟩, ⟨83162,17⟩, ⟨86058,17⟩, ⟨87843,17⟩,
  ⟨88681,17⟩, ⟨88803,17⟩, ⟨89542,17⟩, ⟨90035,17⟩, ⟨90621,17⟩, ⟨92117,17⟩, ⟨93987,17⟩, ⟨94889,17⟩]

theorem certs2_valid : ∀ C ∈ certs2, C.Valid := by decide +kernel

def certs3 : List FCert := [
  ⟨94907,17⟩, ⟨95426,17⟩, ⟨97934,17⟩, ⟨103189,17⟩, ⟨103273,17⟩, ⟨104605,17⟩, ⟨105251,17⟩, ⟨105763,17⟩,
  ⟨108059,17⟩, ⟨108562,17⟩, ⟨113222,17⟩, ⟨113734,17⟩, ⟨114241,17⟩, ⟨115413,17⟩, ⟨116312,17⟩, ⟨117929,17⟩,
  ⟨118087,17⟩, ⟨118414,17⟩, ⟨118820,17⟩, ⟨119011,17⟩, ⟨119253,17⟩, ⟨120026,17⟩, ⟨124982,17⟩, ⟨125122,17⟩,
  ⟨126152,17⟩, ⟨126691,17⟩, ⟨126988,17⟩, ⟨127102,17⟩, ⟨128469,17⟩, ⟨129042,17⟩, ⟨130436,17⟩, ⟨130517,17⟩,
  ⟨130860,17⟩, ⟨130887,17⟩, ⟨566,18⟩, ⟨1109,18⟩, ⟨3811,18⟩, ⟨5772,18⟩, ⟨6229,18⟩, ⟨6301,18⟩]

theorem certs3_valid : ∀ C ∈ certs3, C.Valid := by decide +kernel

def certs4 : List FCert := [
  ⟨7238,18⟩, ⟨7459,18⟩, ⟨8246,18⟩, ⟨8666,18⟩, ⟨10258,18⟩, ⟨10275,18⟩, ⟨11433,18⟩, ⟨13393,18⟩,
  ⟨16400,18⟩, ⟨16936,18⟩, ⟨17196,18⟩, ⟨17316,18⟩, ⟨17955,18⟩, ⟨18008,18⟩, ⟨19025,18⟩, ⟨20138,18⟩,
  ⟨22377,18⟩, ⟨24095,18⟩, ⟨25927,18⟩, ⟨25998,18⟩, ⟨26177,18⟩, ⟨26678,18⟩, ⟨28703,18⟩, ⟨29813,18⟩,
  ⟨30762,18⟩, ⟨30774,18⟩, ⟨30825,18⟩, ⟨33136,18⟩, ⟨36387,18⟩, ⟨39158,18⟩, ⟨40483,18⟩, ⟨45137,18⟩,
  ⟨47153,18⟩, ⟨47273,18⟩, ⟨48834,18⟩, ⟨50808,18⟩, ⟨51588,18⟩, ⟨51911,18⟩, ⟨52058,18⟩, ⟨52201,18⟩]

theorem certs4_valid : ∀ C ∈ certs4, C.Valid := by decide +kernel

def certs5 : List FCert := [
  ⟨53077,18⟩, ⟨53865,18⟩, ⟨54514,18⟩, ⟨55517,18⟩, ⟨57372,18⟩, ⟨57407,18⟩, ⟨58175,18⟩, ⟨58562,18⟩,
  ⟨59202,18⟩, ⟨60414,18⟩, ⟨61219,18⟩, ⟨61767,18⟩, ⟨62139,18⟩, ⟨62658,18⟩, ⟨64223,18⟩, ⟨66851,18⟩,
  ⟨72285,18⟩, ⟨72483,18⟩, ⟨72785,18⟩, ⟨76942,18⟩, ⟨77781,18⟩, ⟨78663,18⟩, ⟨78911,18⟩, ⟨79441,18⟩,
  ⟨79502,18⟩, ⟨79935,18⟩, ⟨81473,18⟩, ⟨85646,18⟩, ⟨86028,18⟩, ⟨86109,18⟩, ⟨86485,18⟩, ⟨87240,18⟩,
  ⟨87258,18⟩, ⟨87570,18⟩, ⟨87751,18⟩, ⟨89794,18⟩, ⟨90130,18⟩, ⟨92286,18⟩, ⟨92848,18⟩, ⟨93384,18⟩]

theorem certs5_valid : ∀ C ∈ certs5, C.Valid := by decide +kernel

def certs6 : List FCert := [
  ⟨93723,18⟩, ⟨94334,18⟩, ⟨94801,18⟩, ⟨95701,18⟩, ⟨96107,18⟩, ⟨96274,18⟩, ⟨97319,18⟩, ⟨99408,18⟩,
  ⟨99689,18⟩, ⟨100434,18⟩, ⟨102427,18⟩, ⟨102569,18⟩, ⟨103099,18⟩, ⟨103139,18⟩, ⟨105887,18⟩, ⟨108533,18⟩,
  ⟨109161,18⟩, ⟨111281,18⟩, ⟨111643,18⟩, ⟨113882,18⟩, ⟨114539,18⟩, ⟨115930,18⟩, ⟨118826,18⟩, ⟨120611,18⟩,
  ⟨121449,18⟩, ⟨121571,18⟩, ⟨122557,18⟩, ⟨123559,18⟩, ⟨124475,18⟩, ⟨125758,18⟩, ⟨127657,18⟩, ⟨128873,18⟩,
  ⟨129749,18⟩, ⟨130339,18⟩, ⟨130631,18⟩, ⟨132935,18⟩, ⟨135103,18⟩, ⟨136661,18⟩, ⟨136775,18⟩, ⟨137595,18⟩]

theorem certs6_valid : ∀ C ∈ certs6, C.Valid := by decide +kernel

def certs7 : List FCert := [
  ⟨139458,18⟩, ⟨139754,18⟩, ⟨143165,18⟩, ⟨143239,18⟩, ⟨145691,18⟩, ⟨146502,18⟩, ⟨147076,18⟩, ⟨148181,18⟩,
  ⟨150641,18⟩, ⟨150697,18⟩, ⟨150855,18⟩, ⟨152603,18⟩, ⟨153193,18⟩, ⟨153863,18⟩, ⟨155733,18⟩, ⟨156174,18⟩,
  ⟨156230,18⟩, ⟨157118,18⟩, ⟨157890,18⟩, ⟨159756,18⟩, ⟨161183,18⟩, ⟨163204,18⟩, ⟨163285,18⟩, ⟨163542,18⟩,
  ⟨164123,18⟩, ⟨166106,18⟩, ⟨166324,18⟩, ⟨166722,18⟩, ⟨167573,18⟩, ⟨168159,18⟩, ⟨170796,18⟩, ⟨171842,18⟩,
  ⟨172040,18⟩, ⟨172116,18⟩, ⟨172221,18⟩, ⟨174525,18⟩, ⟨174929,18⟩, ⟨175686,18⟩, ⟨176839,18⟩, ⟨176863,18⟩]

theorem certs7_valid : ∀ C ∈ certs7, C.Valid := by decide +kernel

def certs8 : List FCert := [
  ⟨177606,18⟩, ⟨179227,18⟩, ⟨180070,18⟩, ⟨183657,18⟩, ⟨185301,18⟩, ⟨186417,18⟩, ⟨187974,18⟩, ⟨189814,18⟩,
  ⟨190421,18⟩, ⟨190852,18⟩, ⟨192163,18⟩, ⟨192455,18⟩, ⟨192669,18⟩, ⟨195665,18⟩, ⟨199445,18⟩, ⟨200410,18⟩,
  ⟨200553,18⟩, ⟨201243,18⟩, ⟨201493,18⟩, ⟨201577,18⟩, ⟨203591,18⟩, ⟨206185,18⟩, ⟨206363,18⟩, ⟨206663,18⟩,
  ⟨210502,18⟩, ⟨211526,18⟩, ⟨215615,18⟩, ⟨216118,18⟩, ⟨216682,18⟩, ⟨217124,18⟩, ⟨217315,18⟩, ⟨217449,18⟩,
  ⟨221405,18⟩, ⟨222577,18⟩, ⟨223788,18⟩, ⟨224995,18⟩, ⟨225827,18⟩, ⟨229164,18⟩, ⟨229191,18⟩, ⟨230204,18⟩]

theorem certs8_valid : ∀ C ∈ certs8, C.Valid := by decide +kernel

def certs9 : List FCert := [
  ⟨230225,18⟩, ⟨231505,18⟩, ⟨234786,18⟩, ⟨235989,18⟩, ⟨236174,18⟩, ⟨236733,18⟩, ⟨237337,18⟩, ⟨238022,18⟩,
  ⟨238034,18⟩, ⟨238380,18⟩, ⟨239805,18⟩, ⟨240052,18⟩, ⟨241927,18⟩, ⟨241955,18⟩, ⟨242333,18⟩, ⟨243491,18⟩,
  ⟨244930,18⟩, ⟨246802,18⟩, ⟨248955,18⟩, ⟨250244,18⟩, ⟨251931,18⟩, ⟨252304,18⟩, ⟨253382,18⟩, ⟨253875,18⟩,
  ⟨253976,18⟩, ⟨254461,18⟩, ⟨254780,18⟩, ⟨258084,18⟩, ⟨258864,18⟩, ⟨259583,18⟩, ⟨261720,18⟩, ⟨261774,18⟩]

theorem certs9_valid : ∀ C ∈ certs9, C.Valid := by decide +kernel

/-- The 392 minimal same-time merger classes with `e ≤ 18`. -/
def certs : List FCert := certs0 ++ certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6 ++ certs7 ++ certs8 ++ certs9

theorem certs_valid : ∀ C ∈ certs, C.Valid :=
  valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (certs0_valid) certs1_valid) certs2_valid) certs3_valid) certs4_valid) certs5_valid) certs6_valid) certs7_valid) certs8_valid) certs9_valid

/-- Collatz ⇔ the directed rule off the certified classes, together with the landed upward
residual of `DirectedFourUpResidualCombined`. -/
theorem collatz_iff_off_up_both :
    (∀ n, 0 < n → ReachesOne n) ↔
      ForwardOff certs ReachesOne ∧ DirectedFourUpResidualCombined.UpResidualBoth ReachesOne := by
  rw [DirectedFourUpResidualCombined.collatz_iff_directed_up_both,
    forward_iff_off OneFamilyChainEndToEnd.reachesOne_shortcut_invariant certs_valid]

end CollatzConjecture.ForwardMergerClasses

#print axioms CollatzConjecture.ForwardMergerClasses.forward_iff_of_hub
#print axioms CollatzConjecture.ForwardMergerClasses.forward_iff_of_merged
#print axioms CollatzConjecture.ForwardMergerClasses.FCert.forward_iff
#print axioms CollatzConjecture.ForwardMergerClasses.certs_valid
#print axioms CollatzConjecture.ForwardMergerClasses.forward_iff_off
#print axioms CollatzConjecture.ForwardMergerClasses.collatz_iff_off_up_both
