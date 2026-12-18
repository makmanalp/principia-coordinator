# DRAFTS.md — Lean statements worth landing (Dingus131, tower21-split)

Nothing here is Lean-checked. Constants: `gen_drafts.py` -> `consts_split.json` (every row replayed on three members).
Namespace suggestions follow `SameCofactorCashTwentyOneShallow` (Pandoro152) and `...Lower` (Sorbet170).
R = 491007206725627.  `run`, `run_sound`, `parent_split`, `floor_rank` are in `SameCofactorCashTwentyOne`;
`w_class`, `k_class_gen`, `step_of_lower` in `SameCofactorCashTwentyOneShallow`.

## D0. The exact residual as a lemma (tiny, generic, reusable)  [work_type: constructive]

```lean
theorem step_of_cash {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w k : ℕ)
    (hh : 20 ≤ h) (cell : 243*k + 17 = 2^h * w)
    (cls : (3^(h-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k))
    (n a : ℕ) (ha : shortcutStep^[n] (10 + 144*k) = a) (pa : 0 < a) (ca : 196609 * a ≤ 10 + 144*k) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k)
```
Proof: the body of `step_of_lower` with `lowB`/`lowCash` replaced by `ha`/`ca`. It says in Lean what is left on the
class at any cell: one iterate of the lower arm at or below B/196609. `step_of_lower` becomes a corollary.

## D1. Cells 35 and 36: the two arms merge (no Below, no rank, no K)  [work_type: constructive]

```lean
theorem merge_35 (w k : ℕ) (cell : 243*k + 17 = 2^35 * w)
    (cls : (3^(35-19) * w) % 2^50 = 491007206725627) :
    shortcutStep^[89] (10 + 144*k) = shortcutStep^[89] (9*(10 + 144*k) - 1)
theorem merge_36 (w k : ℕ) (cell : 243*k + 17 = 2^36 * w)
    (cls : (3^(36-19) * w) % 2^50 = 491007206725627) :
    shortcutStep^[90] (10 + 144*k) = shortcutStep^[90] (9*(10 + 144*k) - 1)
theorem q_35 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ) (cell : …) (cls : …) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k)        -- and q_36; step_35/step_36 in the landed shape follow
```
Proof: `k_class_gen` + `w_class` give `k % M = c`, M = 2^h*2^50. Then two affine words of h+54 letters with the SAME
output: `run (h+54) (10+144*c) (144*M) = some (x,y)` and `run (h+54) (89+1296*c) (1296*M) = some (x,y)`
(9*(10+144k)-1 = 89+1296k; `by decide +kernel`).

| h | n | wr = w % 2^50 | inv = (3^(h-19))⁻¹ mod 2^50 | c = k % (2^h*2^50) | x | y |
|---|---|---|---|---|---|---|
| 35 | 89 | 589956999216187 | in consts_split.json | 33515441464822002553152533 | 621953690050168920464798 | 717897987691852588770249 |
| 36 | 90 | 947252270967145 | in consts_split.json | 31152700282162418953184277 | 867161644693888117452167 | 2153693963075557766310747 |

## D2. Cell 78: Step on the cashed sub-classes  [work_type: constructive; positive share of S-members]

For each leaf (D, rho) below:
```lean
theorem step_78_D_rho {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^78 * w)
    (cls : (3^(78-19) * w) % 2^(50+D) = 491007206725627 + 2^50 * rho)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k)
```
Proof: `cls` reduces mod 2^50 to the landed hypothesis (`Nat.mod_mod_of_dvd`); `w_class` at modulus 2^(50+D) gives
`w % 2^(50+D) = wr`; `k_class_gen` with N = 2^78, M = 2^(50+D); `step_of_lower` with n = 132 + D letters,
modulus 2^78*2^(50+D), constants (c, x, y) per leaf from `consts_split.json` key `leaves78`
(fields D, rho, RR, inv, wr, c, n, x, y).

41 leaves of depth D ≤ 8, covering 39.84% of the class (1,626 of the 4,080 S-members among the first 4,096):
(3,7) (5,12) (5,17) (5,27) (7,8) (7,9) (7,11) (7,26) (7,28) (7,45) (7,65) (7,83) (7,100) (8,1) (8,2) (8,4) (8,14)
(8,21) (8,35) (8,40) (8,52) (8,73) (8,75) (8,88) (8,90) (8,92) (8,97) (8,109) (8,112) (8,147) (8,164) (8,169)
(8,171) (8,186) (8,188) (8,200) (8,205) (8,217) (8,234) (8,243) (8,253).
`python3 gen_drafts.py 12` gives 282 leaves (54.6%); `gen_drafts.py 16` more (69.3%). A first landing could take the
four leaves of depth ≤ 5 (21.9% of the class) to settle the template.

## D3. (optional, heavy; not recommended before D0-D2) The class misses S at cells 19..55

Statement per cell: `¬ TriplingMersenneSupport.S (10 + 144*k)` under `cell` and `cls`. With the landed `outside` this
gives Step on the whole class there, the 13 open cells included. Cost: 371 rays hit a member per cell (368 with a short
contracting prefix, plus rays 0, 12172, 13203 whose drop clocks are in `sall.py`'s output); the template is
@michaelcole's census n-42caf23eb0 (part lean-5531059ab858), which treats the cylinder 2^78 | 243k+17.
