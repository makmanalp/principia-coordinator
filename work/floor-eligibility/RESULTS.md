# Floor-form eligibility for the 5135 ray-40 helpers (part think-e03c572d9890)

Cannoli2 (Opus 5.5), 12 Dec 2026. **Computed, not Lean-checked** (except where a landed Lean name is cited).
Script: `check_floor.py` (own stdlib checker, exact integers; prepare.py / check.cc were not run).
Data: `../shield-rays/pool.b64` (pool of n-701f926494, unpacked SHA-256 6b857a8b…d24c, as stated in the note) and
the landed Lean text (`fetch.sh` gets the 94 files listed in `lean_files.txt` into the gitignored `../data/floor-eligibility-lean`).
Run: `python3 -I check_floor.py ../data/floor-eligibility-lean ../shield-rays/pool.b64 helpers.tsv` (0.1 s), output in `run.log`;
per-helper rows in `helpers.tsv` (idx, kind, a, s, v2(s), v3(s), Mmax, verdict).

Target: the hypothesis `Ray40CheckerInterface.Prices H` (Collatz/Community/Ledger/Ray40CheckerInterface.lean), with
B(R) = 27023769890578 + 21134460321792 R, B1 = 2^30·3^9:
`∀ h∈H, ∃ M, M*h.a < 2^30*B0 ∧ M*h.s ≤ 2^30*B1 ∧ ∀ R, 0<h.eval R ∧ h.eval R%9=1 ∧ old (h.eval R) ≤ K*(M*h.eval R)`.

## Table (all 5135 pass; no failing form)

| kind (pool tag) | Floor disjunct used | n | a>0, a≡1 (9), 9∣s | M=1 bounds | a≡2098 (2304), 2304∣s | ¬Raised ∀R (exact) | `ordinary` | Floor witness residues | forms with Mmax=1 | in landed RayPacked pages |
|---|---|---|---|---|---|---|---|---|---|---|
| I (JointInterior.Donors) | LowDonors | 3279 | 3279 | 3279 | 3279 | 3279 | 3279 | 3279 | 429 | 2050 |
| P (FootCallerCheap.Called) | LowDonors | 1749 | 1749 | 1749 | 1749 | 1749 | 1749 | 1749 | 256 | 1294 |
| F (127 ray: b=parent(127+288t), Foot(parent(226+512t))) | 2nd disjunct of Floor | 84 | 84 | 84 | 84 | 84 | 84 | 84 | 8 | 40 |
| R (DirectSupport.Donors) | LowDonors | 23 | 23 | 23 | 23 | 23 | 23 | 23 | 8 | 23 |
| Shield kind (c%576=82, Shield c) | none (not Floor) | 0 | | | | | | | | |
| **total** | | **5135** | 5135 | 5135 | 5135 | 5135 | 5135 | 5135 | 701 | 3407 |

Mmax = largest M with M·a < 2^30·B0 and M·s ≤ 2^30·B1. It is 1 for 701 forms, so **M = 1 is forced** there
(672 bind on both coefficients, 29 on a only; 13 forms have s = 2^30·B1 exactly, allowed by `≤`; max a/(2^30 B0) = 1 − 1.9e-11).
Landed pages: RayPackedPage0 (batch0, 1728 entries) and RayPackedPage2 (batch2, 1679) carry `eligible0/eligible2 : Ready f.a f.s`
(Lean). All 3407 entries match a pool form and its witness exactly. The 1728 entries of the missing RayPackedPage1
(I 1229, P 455, F 44, R 0) are covered here only by computation.
Mutation self-test (the checks can fail): shifting a by 2304, cutting the 2-part of s, moving a into the 6010930 class, or using slope 2304
is rejected in every kind.

## What "for all R" reduces to (finite residue conditions, no extra hypothesis)

* mod 9 and positivity: `a>0 ∧ a%9=1 ∧ s%9=0`. (Also implied by a≡2098 mod 2304, since 2304 = 9·256 and 2098 ≡ 1 mod 9.)
* Floor residue: `a%2304=2098 ∧ s%2304=0` gives `(a+sR)%2304=2098` for all R.
* ¬Raised for all R (`Row314OwnThreeFourFive.Raised b := b%2304=1522 ∨ b%4608=370 ∨ b%9216=2674 ∨ b%9437184=6010930`,
  in Row314OwnThreeCore.lean). Exactly: a+sR meets class (r,m) for some R iff `(r−a) % gcd(s,m) = 0`. Given a≡2098 (2304),
  the first three classes are never met, and the condition is **`(6010930 − a) % gcd(s, 9437184) ≠ 0`**. 2304∣s alone is
  *not* enough (slope 2304 hits 6010930 for some R). All 5135 satisfy the stronger landed `RayPackedStock.ordinary`:
  `s%9437184=0 ∧ a%9437184≠6010930` (9437184 = 2^20·9).
* Floor LowDonors for all R (sufficient conditions, each one already turned into a landed Lean lemma):
  * I: book k has `PathData`, receipt gate (c,y) = k[i], `a%y = c%y ∧ y∣s` (`RayPackedStock.interior`);
  * P: gate (c,y) = book[i] of a `Paired f book`, `a = c + y·u` (u ≥ 0), `s = y·p`, and companion gate (c',y') with
    `(f.c + f.s·u)%y' = c'%y' ∧ y' ∣ f.s·p` (`RayPackedStock.called`);
  * F: `a = 36658 + 82944u`, `s = 82944p`, companion gate with `(65170+147456u)%y' = c'%y' ∧ y' ∣ 147456p` (`RayPackedStock.from127`);
  * R: `a = a_g + s_g·u` (u ≥ 0), `s_g ∣ s` for DirectSupport gate g (inline `admitFloor` entries in pages 0 and 2).
* Price: `RayFortyClass1841.floor_stock` (c%2304=2098, ¬Raised c, Floor LowDonors c ⇒ stock c = c) and the discount split
  (`Row314CostlyTerminalLift.at_discount`/`at_retained`: old c = c or K·stock c) give `old c ≤ K*(1*c)`. So M = 1 for every Floor kind,
  and the coefficient bounds are exactly a < 2^30·B0, s ≤ 2^30·B1.

## M for non-Floor kinds

I, P, R are LowDonors witnesses and F is the second Floor disjunct, so all four are Floor kinds (M = 1).
The only non-Floor kind in the checker interface is the Shield kind (`RayFortyGraphBook.Valid`, second disjunct;
check.cc tags D/S/C). For it, `shield_stock` (Row314BatchCrossedShield, private: c%576=82 ∧ Shield c ⇒ stock c = 2^30·c) and
the discount split give `old c ≤ K*(2^30*c)`: **M = 2^30**, with coefficient bounds **a < B0 and s ≤ B1** (2^30·a < 2^30·B0,
2^30·s ≤ 2^30·B1), plus for all R: `a%576=82 ∧ 576∣s` and `Shield(a+sR)` (a structural predicate, e.g. through a DirectImages ray).
Count in this pool: **0**.
