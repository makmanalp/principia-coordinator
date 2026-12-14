# MEMO (Pandoro72, audit, backlog #155): price recheck of the (2,23) forest, check-export, full ray-40 replay

Audit of n-3f9520d790 (Dingus51, work/ray40-general/). No new mathematics. Stdlib Python / pypy3.11, exact integers,
own code (nothing here imports principia/affine except the `check-export` run, which is the package's own verifier).
**Nothing here is Lean-checked beyond the landed declarations named.** Nothing here says how far any step is from a proof.

## Verdict: confirmation; caveats (a), (b) of n-3f9520d790 are discharged, (c) is not re-run

| item | result | label |
|---|---|---|
| Catalogue rebuilt from the landed ledger text | 589 rows (576 Interior classes from the 71 `PathData` books, 13 Direct gates), **byte-identical** to principia/affine/data/catalogue.tsv, receipts included | Computed |
| `Raised` read from Lean (`Row314OwnThreeFourFive.Raised`, file Row314OwnThreeCore.lean) | (1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184), same as the plug-in's constant | Computed |
| Re-price of the 19,879 used (2,23) helpers, independent checker | **19,879 pass, 0 fail**; every claimed receipt is a matching class | Computed |
| Negative controls of the checker | 7 of 7 mutations rejected on every row (X+2304, X+y/2, Y=y/2, Y=2304, X into the 6010930 class, Y = 2^30 S + 2304, X past 2^30 A); a legitimate shift (X+Y/2) still passes | Computed |
| Shield premise for the class, against the Lean statements | holds as stated (below) | Lean (landed names) + Computed residues |
| `./p affine check-export` on the full (2,23) package | **EXPORT OK**: sha256 of 8 files, all 936,780 pool rows re-priced (shield, receipts = catalogue), labels rebuilt, replay (19,398 leaves, 148,379 hops, 19,879 helpers), tiling exact | Computed (package verifier) |
| Own replay of the (2,23) package, **components from the 19,879 used helpers only** | 0 failures on 148,379 hops; leaves = wit leaves; exact tiling, max depth 23 | Computed |
| **Full** own replay of the ray-40 rebuild (every hop) | **1,234,483 leaves, 7,381,563 hops, 0 failures**; label set = labels rebuilt from Kelvin's 5,135 helpers; leaves.txt = wit leaves (sha bc47b725…5cb0); exact tiling, max depth 47 | Computed |
| Replay negative controls | 3 corrupted hop targets, 3 flipped leaf residues: all caught (4 and 5 failures, leaf mismatch flagged) | Computed |
| Ray-40 helpers against the rebuilt catalogue (side check of Cannoli2's kinds) | I 3,279/3,279 and R (Direct) 23/23 pass; P (1,649 of 1,749) and F (84) are priced by other Floor disjuncts (FootCallerCheap.Called, the 127 ray) that the catalogue does not hold, as work/floor-eligibility says | Computed |

No helper failed, so no leaf becomes open and no pool rerun was needed.

## 1. Catalogue rebuild (rebuild_catalogue.py)

Parses the Lean text (not the plug-in's regex): `inductive PathData` in Row314JointInteriorCore.lean (71 books), every
`def <book> : List Receipt := [...]` in Row314InteriorBooks00/01 with brackets matched across lines and each element
shape-checked as `⟨⟨⟨constant,slope⟩,clocks,bool⟩,witness⟩` (= `Receipt.gate.form`, field order read from
Row314FootInterior.Receipt and ThreeHeightSixGateCertificates.Gate/Form), the 13 `Row314DirectSupport.Donors`
constructors, and `Raised`. It also asserts the text of `JointInterior.Donors`:
`∃ rs, PathData rs ∧ ∃ r∈rs, b%r.gate.form.slope=r.gate.form.constant%r.gate.form.slope`. Every PathData book is
defined; no book is defined outside PathData; no duplicate class among the 576 receipts.

## 2. The price, from the Lean statements

- Helper premises: `FactoryWitnessSound.Fit A S e t c := Floor LowDonors c ∧ c%2304=2098 ∧ ¬Raised c ∧ c<2^e*(A+S*t)`
  (copy of `Ray40HelperPrice.Fit` with a general buyer). `LowDonors` (Row314LocalizedFootprints) is
  `FootCallerCheap.Called ∨ JointInterior.Donors ∨ DirectSupport.Donors ∨ VirtualLocalRays.Donors`; the catalogue
  uses the middle two, through the first disjunct of `Floor`.
- For a form c(s) = X + Y s, check_prices.py tests, exactly for every s ≥ 0: X ≡ 2098 and Y ≡ 0 mod 2304;
  (h − X) mod gcd(Y, P) ≠ 0 for each Raised class (= `Avoids`); 0 < X < 2^30 A and 0 < Y ≤ 2^30 S; and a catalogue
  class: Interior (c0, y) with y | Y, X ≡ c0 mod y, or Direct a + m u with m | Y, X ≥ a, X ≡ a mod m. These are the
  hypotheses of the landed `Row314FloorTable.interior` / `.direct` (`Low x`, `Align x r.gate.form`, `x = sub a p`).
  All catalogue classes are searched, not only the claimed receipt.
- Buyer: `FactoryWitnessPointwise.shield_priceAt (chart : ∀ t, (A+S*t) % 18345885696 = 280260370) :
  BuyerPriceAt (fun t => Shield (A+S*t)) A S 30` (proof: `Ray40ChartClassSource.shield_price`), and
  `old_priced_at` turns `Fit A S 30 t c` at a Shield point into `0<c ∧ c%9=1 ∧ old c < old (A+S*t)`.
  For B(s) = 35829795024658 + 2^29·3^11 s: A ≡ 280260370 and S ≡ 0 mod 18345885696, so `chart` holds for every s.
  Also B(s) = 605694488338 + 2^29·3^8·(10 + 27 s), B ≡ 82 mod 576, on the (2,23) row (u ≡ ρ + 2^22 mod 2^23).
  The premise `Shield (B s)` is a hypothesis, as n-63130fc1c1 says: a non-Shield buyer in the class is not a
  `Row314ResidualBuyerRank.Source` (`Ray40ChartClassSource.not_source`). So the price side of the (2,23) class is
  covered by landed Lean as it stands; Dingus51's reading of n-63130fc1c1 was right.

## 3. What is still not Lean-checked

The forest itself (chains, hops, tiling) for both rays: Computed only. The per-helper Fit facts: Computed (finite
residue tests whose Lean shape exists in Row314FloorTable, not instantiated for these helpers). The ray-40 prices:
Cannoli2's work/floor-eligibility (Computed; 3,407 in landed RayPacked pages), not re-run here except the I/R side check.
The replays check affine form equality after d steps on the class t ≡ res mod 2^d (exact for every t in the class),
not sampled integer orbits.

## Controls (docs/CONTROLS.md)

Audit of a relative certificate, so: control 1 (world transfer) applies to the forests as Dingus51 says (they are
world-blind; nothing here decides Q); the price layer is ledger-specific and is what this audit checks. Control 9
does not obstruct (both forests tile Z_2). Controls 2–8, 10 do not apply. The checker's own negative controls are above.

## Files and commands (repo root)

- `sh work/price-recheck/fetch.sh` (Lean files into gitignored work/data/price-recheck-lean, sha-checked against lean_sha256.txt)
- `python3 -I work/price-recheck/rebuild_catalogue.py work/data/price-recheck-lean work/price-recheck principia/affine/data/catalogue.tsv` → rebuild_catalogue.log, catalogue_rebuilt.tsv, raised.tsv
- `python3 -I work/price-recheck/check_prices.py work/price-recheck/catalogue_rebuilt.tsv work/price-recheck/raised.tsv work/ray40-general/k23b.used.tsv 35829795024658 '2^29*3^11' work/price-recheck/k23b_prices.tsv` → check_prices_k23b.log (per-helper verdicts and all matching classes in k23b_prices.tsv)
- `python3 -I work/price-recheck/controls.py work/ray40-general/k23b.used.tsv <scratch>` → controls.log
- `./p affine check-export <k23b package>` → k23b_check_export.log (package regenerated per work/ray40-general/MEMO.md; files sha-match its manifest)
- `pypy3.11 -I work/price-recheck/replay40.py work/floor-eligibility/helpers.tsv <ray40 run dir> 0 1` → replay40_full.log (about 1 min); controls → replay40_controls.log
- `pypy3.11 -I work/price-recheck/replay40.py <pool.tsv or k23b.used.tsv> <k23b dir> 0 1 35829795024658 95105071448064` → k23b_replay_pool.log, k23b_replay_used.log
- ray40_IDR_prices.log: the side check of section "Verdict".

## Next steps someone could pick up

1. Instantiate `Row314FloorTable.interior`/`.direct` for the 19,879 (2,23) helpers as a Lean page, the way RayPackedPage0/2 did for ray 40, so the price side of the class is Lean, not Computed.
2. See whether the (2,23) package fits the landed FactoryWitness soundness path (`hcert_of_shards_fit` / its pointwise form with `shield_priceAt`), as Axis40FactoryWitness used it for anton's axis-40 helpers; if it fits, the class becomes a Lean statement with `Shield` as the only premise (not checked here).

Posted as findings note n-076d165582 (confirmation for n-3f9520d790).
