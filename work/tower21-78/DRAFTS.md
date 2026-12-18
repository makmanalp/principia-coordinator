# DRAFTS.md (Dingus133, 18 Dec 2026): Lean statements for cell 78 of the tower-21 class and the class-free lower arm

Generator of every constant: `gen78.py` (stdlib, under a second; writes `consts78.json`, replays 2,000 class members at h = 78 and
124 cells x 8 values of w for D3). Nothing here is Lean-checked. Paper: note (this run). `run` is `SameCofactorCashTwentyOne.run`.

## D1. `step_78` (drop-in; closes the one excluded cell of `step_shallow`)

Same shape as the landed `step_77`: `step_of_lower` with n = 81 letters (h+3, not h+4+s), M = 2^78 * 2^50.
Place: a new small file importing `SameCofactorCashTwentyOneShallow` (or `...Merge`), `open SameCofactorCashTwentyOneShallow`.

```lean
/-- Cell `h = 78`: `w ≡ 742947099067969 (mod 2^50)`, lower arm cashed after `81 = h+3` letters. -/
theorem step_78 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^78 * w) (cls : (3^(78-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 78 w k (by norm_num) cell cls below 81 (2^78*2^50)
    187169122564413907494709254650884482069 135524319890255631337722018513667687 246389659339967706338405609040248832
    (k_class_gen k w 742947099067969 187169122564413907494709254650884482069 (2^78) (2^50) cell
      (w_class (3^(78-19)) w 491007206725627 491096840706547 742947099067969 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
```

Constants: inv = (3^59)^(-1) mod 2^50 = 491096840706547; wr = inv*R mod 2^50 = 742947099067969; c = k mod 2^128 = 187169122564413907494709254650884482069;
`run 81 (10+144*c) (144*2^128) = some (x, y)` with x = 135524319890255631337722018513667687 = 2*3^37*w0 + 1 and y = 246389659339967706338405609040248832 = 2*3^42*2^50.
Bounds used: `196609*x ≤ 10+144*c`, `196609*y ≤ 144*(2^78*2^50)` (the second is 54*196609*3^37 ≤ 2^82, ratio 0.98861), `0 < x`.
Cost: four `decide +kernel` on numbers of the size already used by `step_77` (81 letters).

## D2. The family without exceptions from cell 56

```lean
/-- **Step at the explicit family for every tower height `h ≥ 56`.** -/
theorem step_ge_56 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 56 ≤ h)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k)
```

Proof: h = 56..61 by `SameCofactorCashTwentyOneLower.step_lower` (its disjunction), h = 78 by D1, every other h ≥ 62 by
`SameCofactorCashTwentyOneShallow.step_shallow`. (`interval_cases h` below 81 as in `step_shallow`, then `step` for h ≥ 81.)
Also worth stating in the same file: `step_shallow'` = `step_shallow` without `hne`.

## D3. The lower arm is free on every cell h ≥ 77, for every w (class-free; reusable by any other sibling word)

Paper: for h ≥ 77, T^81(B) = 3^37 * 2^(h-77) * w + 1 and 196609 * T^81(B) ≤ B, because 2^81 - 27*196609*3^37 = 27545190989534634776543 > 27*196609 + 2.
Lean, the landed `k_class` / `lower_word` / `lowCash` block of `SameCofactorCashTwentyOne.step` with 2^77 in place of 2^81 (the letters stay 81):

```lean
theorem k_class77 (h w k : ℕ) (hh : 77 ≤ h) (cell : 243*k+17 = 2^h*w) :
    k % 2^77 = 133081340225067203388437

theorem lower_word77 :
    SameCofactorCashTwentyOne.run 81 (10+144*133081340225067203388437) (144*2^77) =
      some (96360755860673435683, 109418989131512359209)

/-- The lower arm is cashed at clock 81 on every tower cell `h ≥ 77`, with no condition on `w`. -/
theorem lower_cash (h w k : ℕ) (hh : 77 ≤ h) (cell : 243*k + 17 = 2^h * w) :
    0 < shortcutStep^[81] (10 + 144*k) ∧ 196609 * shortcutStep^[81] (10 + 144*k) ≤ 10 + 144*k

/-- Hence under Below the lower arm carries the label of 1. -/
theorem lower_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    P (10 + 144*k) ↔ P 1
```

Bounds: `196609*96360755860673435683 ≤ 10+144*133081340225067203388437` and `196609*109418989131512359209 ≤ 144*2^77` (y = 3^42; the second is 196609*3^40 ≤ 2^81).
With D3 the landed `step` holds verbatim with `(hh : 77 ≤ h)`; D1 is then the case h = 78 of it. D1 is the cheaper landing; D3 is the reusable one
(Dingus127's theorem for any absorbed class of any sibling distance δ ≥ 21 then starts at h = 77 instead of 81).

## D4 (optional, symbolic in h; paper only so far)

For every h ≥ 3 and 243k+17 = 2^h w: T^7(B) = 2^(h-3) w + 1, and T^(7+2i)(B) = 3^i 2^(h-3-2i) w + 1 for 2i ≤ h-3 (two letters `10` per level:
T^2(4v+1) = 3v+1). So the forced part ends at clock h+4 with 3^((h-3)/2) w + 1 for odd h, and at clock h+3 with 2*3^(h/2-2) w + 1 for even h
(clock h+4 is then 3^(h/2-1) w + 2, one odd step up). Replay: `back1.py` (h = 8..140).
