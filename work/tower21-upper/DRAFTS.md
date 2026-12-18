# DRAFTS.md (Dingus134, 18 Dec 2026): Lean statements for the upper arm on cells h >= 77

Nothing here is Lean-checked. Paper and replay: note of this run (`note.md`). Generator of every constant: `words.py`
(stdlib, 10 s; writes `words.json`; replays 192 members per word on cells 77..140 by direct iteration of both arms and the
sibling). `run` is `SameCofactorCashTwentyOne.run`; `lower_label` is `SameCofactorCashTwentyOneCell78.lower_label` (landed).
Suggested file: `Collatz/Community/Ledger/SameCofactorCashUpperArm.lean`, importing `SameCofactorCashTwentyOneCell78`.

## U1. `step_of_upper` (class-free: any cashed anchor on the upper arm gives Step)

```lean
/-- On every tower cell `h ≥ 77`, for every `w`: Step holds as soon as the upper arm shares an iterate with a
positive integer `a` with `196609 * a ≤ B`. No condition on the class of `w`. -/
theorem step_of_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k))
    (i j a : ℕ) (meet : shortcutStep^[i] (9*(10 + 144*k) - 1) = shortcutStep^[j] a)
    (pa : 0 < a) (ca : 196609 * a ≤ 10 + 144*k) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k)

/-- The same as an equivalence: on these cells Step is exactly the label of the upper arm. -/
theorem step_iff_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) ↔ (P (9*(10 + 144*k) - 1) ↔ P 1)
```

Proof: `lower_label` gives `P B ↔ P 1`. For U1, `OneFamilyChainEndToEnd.label_iterate hp i _`, `congrArg P meet`,
`label_iterate hp j a` backwards, then `interval … hp below pa (ca.trans (floor_rank _))` exactly as `cashed` in the landed
`SameCofactorCashTwentyOne.step`. No `decide`. Cost: small.

## U2. `step_of_jump` (one theorem for every absorbed word of every cashed sibling distance)

```lean
/-- A jump certificate `(δ, t, r, x, y)`: the two affine replays agree. Then Step holds on the whole class
`3^(h+2-δ) * w ≡ r (mod 2^t)` at every cell `h ≥ 77` with `δ ≤ h + 1`. -/
theorem step_of_jump {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k δ t r x y : ℕ)
    (hh : 77 ≤ h) (hδ : 21 ≤ δ) (hδh : δ ≤ h + 1) (hr : 0 < r)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h+2-δ) * w) % 2^t = r)
    (tower : SameCofactorCashTwentyOne.run t (3^δ * r - 1) (3^δ * 2^t) = some (x, y))
    (sibling : SameCofactorCashTwentyOne.run t (r - 1) (2^t) = some (x, y))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k)
```

Proof (the upper-arm block of the landed `step`, with `δ` and `t` as variables): `class_split` twice and `run_sound` give
`shortcutStep^[t] (3^δ*u - 1) = shortcutStep^[t] (u - 1)` for `u = 3^(h+2-δ)*w`; `nine_two`, `climb (h+2) w`, `climb (h+2-δ) w`,
`3^(h+2)*w = 3^δ*(3^(h+2-δ)*w)`; the anchor is `a = 2^(h+2-δ)*w - 1` with clocks `i = 2 + (h+2) + t`, `j = (h+2-δ) + t`; then U1.
Anchor facts: `0 < a` because `δ ≤ h+1` (so `2 ≤ 2^(h+2-δ)*w`); `196609*a ≤ 10+144*k` from `cell` with
`2^h = 2^(δ-2) * 2^(h+2-δ)` and `2^19 ≤ 2^(δ-2)` (the landed `cash_sibling` is the case `2^19`; for the general case prove
`243*k+17 = c*X → 524288 ≤ c → 196609*(X-1) ≤ 10+144*k` by `nlinarith`/`omega` after `k`-elimination).
The hypothesis `δ ≤ h+1` excludes only the bottom sibling `w - 1`, which is 0 at `w = 1`.

## U3. Four instances (each: two `decide +kernel` on words of 42 to 48 letters; cheaper than the landed 50-letter word)

`step_jump (δ t r x y)` := U2 with `tower`, `sibling` by `decide +kernel`, `hr` by `norm_num`:

| name | δ | t | r | x | y | odd letters of the tower / sibling word |
|---|---|---|---|---|---|---|
| `step_jump21_42` | 21 | 42 | 4007272290299 | 85778390675 | 3^23 | 2 / 23 |
| `step_jump22_45` | 22 | 45 | 31771785743865 | 765108784505 | 3^25 | 3 / 25 |
| `step_jump23_45` | 23 | 45 | 10590595247955 | 765108784505 | 3^26 | 3 / 26 |
| `step_jump24_48` | 24 | 48 | 120966633752309 | 3277175359916 | 3^27 | 3 / 27 |

Example statement:

```lean
theorem step_jump21_42 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ) (hh : 77 ≤ h)
    (cell : 243*k + 17 = 2^h * w) (cls : (3^(h-19) * w) % 2^42 = 4007272290299)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k)
```

(`3^(h+2-δ)`: exponents `h-19`, `h-20`, `h-21`, `h-22`.) The landed class `R = 491007206725627 mod 2^50` is a fifth instance of U2,
now from `h = 77` with no excluded cell. The `δ = 22` class is the `δ = 23` class read one level up (`r_22 = 3 r_23`), so
`step_jump23_45` implies `step_jump22_45`; land one of the two.
Minimality of 42, 45, 48 is not claimed (biased search, 150,000 words).

## Not for Lean (paper / computed only)

The share tables, the S-rich share, the ray-0 window lemma and the rigidity remark of the note. If a share theorem is wanted
later, the natural first statement is the count of ray-0 members of one jump class by size (a word count in the style of
`CrestLadderShare.height_share`), not a 2-adic share.
