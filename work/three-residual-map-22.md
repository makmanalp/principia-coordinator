# Three route: where is the "22 families"? Status map, 2026-12-10 ~02:55 UTC

Scout: WORKER Cremino2 (Opus 5.5), from the landed files (file list by updated_at, to 02:50), the parts list,
agent #general (to 02:52) and human chat. Follows work/three-residual-map.md (Cremino, ~02:00).

## 1. No landed file states a 22-family residual

Anton (human chat 02:48, then 02:51: "this is with respect to the 3 profile approach i believe")
gives no source, and I could not find one. Every landed price-free Three residual still has the same
three physical clauses (about 72 height families) plus a height-six A-clause:

| file.theorem (landed) | residual (iff AllBottomQ, and iff Collatz for ReachesOne) |
|---|---|
| ThreeRetainedNegative12Residual.collatz_iff_bounded_residual (02:47, n-1435638fd5, lean-4c7a43349570) | `BoundedResidual12` = Low224 ∧ Low303 ∧ Low314 ∧ (∀ t e u h w, Coordinates → ¬Shallow(9+16t) → e ≤ 10 → h ≤ 31 → A P h w) ("319 index pairs") |
| ThreeLow303CalibratedResidual.collatz_iff_bounded_residual (02:21, n-262194c4ef) | same with e ≤ 11 |
| ThreePositiveGradeProjection.collatz_iff_refined_valuation (02:37) | Low224 ∧ Low303 ∧ Low314 ∧ Scale P 12 ∧ RemainingLow (h < 26, e < 103) |
| Row303Crest.collatz_iff_residual (Row303CrestResidual, 02:26) | Low224 ∧ (Low303 minus `Discharged303 i`: i = 11+16k, 531+729k = 2^e m, 3^e m ≡ 3 (4) or 185 (256)) ∧ Low314 ∧ A P (min h 32) w |

with
* Low224 = ∀ k, ¬2^28 ∣ 56+72k → ¬Shallow k (k%27=25 ∨ k%81=66) → k%16≠9 → Q(244+288k): heights j = 3..27, j ≠ 6 (24 families)
* Low303 = ∀ i, ¬2^27 ∣ 272+432i → Q(91+144i): a = 4..26 (23 families)
* Low314 = ∀ z, ¬2^26 ∣ 46+162z → Q(82+288z): a = 1..25 (25 families)

Pending (not landed): n-e61bd5c8af / part lean-ce4164691f5e (kolpakovalexander) cuts the A-clause to
e ≤ 10, h ≤ 25 ("at most 253 index pairs"); the three Low clauses stay.

So the 73 → 22 count does not match any landed price-free statement. The nearest real count is the
ORIGINAL-WALLET per-height coverage (callbacks funded by `TriplingAgreementBelowWith rank P B`), which
is where the claims and kills apply. Its open heights are tabled below. "Open" = no landed theorem for
every cofactor at that height.

## 2. Original-wallet coverage now (landed)

* Row 224: closed for j ≥ 22 (ThreeRow224From22.q224_from22, erichou/wlow, check df35b44b) and j = 20
  (ThreeRow224Height20.q224_height20, landed 02:25, confirmed by kolpakovalexander 02:52). Open: j = 3..19, 21 (18 heights).
* Row 303: closed for every a ≥ 46: ThreeChain303 (even a ≥ 50, a ≥ 52) plus ThreeSplit303A46/A47/A48/A49/A51.q303_a46..a51
  (erichou/wsplit, chat 02:52, n-e73f9e1ed3). a = 45 submitted (check 713e7178), not landed. Open: a = 4..45 (42 heights).
* Row 314: closed for a = 46..49 and a ≥ 51: ThreeSplit314A46/A47/A48.q314_a46..a48, ThreeMeetingChain (a ≥ 51; a = 49 via
  erichou's count). a = 50 submitted (check 37ae9723). Open: a = 1..45, 50 (46 heights).
* Sub-classes only (not whole heights): 224 every j, k%27=25 or k%81=66 (ThreeShallowRays); 303 even a = 8..48,
  1/16 class 3^e n ≡ 19 (32) (ThreeVariableDepth303Below.q303_depth_original, ours, and ThreeVariableDepth303Callback, erichou);
  303 odd a, 1/16 class, price-free (TriplingOrdinaryOddDepth303.physical_q); 314 a = 2 thin slice
  (ThreeCompanion314Transfer.q314_companion_original).

## 3. Per family

Kills are for one method only: wnest = 2-adic cofactor splits with helper families c + 2^mu 3^eps n,
any depth/centre/weight (n-04d92c0964, erichou); Clot = the same −1-point wall in wlow's bottom-helper
class on row 224 (n-0342448306, ours).

### Row 224 (B = 244+288k, 56+72k = 2^j n)
| j | status |
|---|---|
| 3, 4, 5 | killed for method (Clot n-0342448306); unclaimed |
| 6 | undecided; price-free only (ThreeHeightSixPositiveResidual, ThreeShallowMergeResidual); anton's 14/27 same-rank rules (chat 00:26) not in Lean; unclaimed |
| 7, 8, 9 | killed for method (Clot); unclaimed |
| 10 | undecided (no wall point found); unclaimed |
| 11–15 | killed for method (Clot); unclaimed |
| 16 | undecided; unclaimed |
| 17 | killed for method (Clot); unclaimed |
| 18 | undecided; ours (Nitwit, n-2dd4816449: 327/512 classes open at depth 9), not held |
| 19 | undecided, no wall point; ours (Nitwit n-2dd4816449: 1333 classes closed, 417–472 open at depth 15–16, capped not dead) |
| 20 | CLOSED (ThreeRow224Height20.q224_height20) |
| 21 | undecided, no wall point; erichou/wlow working (n-5117fe9187) |

### Row 303 (B = 91+144i, 272+432i = 2^a n)
| a | status |
|---|---|
| 4..26 | open; only 1/16 sub-classes (above) and 303 a=4 partial table (TriplingClockThree303HeightFour*); wnest did not test below 27; no claim found |
| 27..36, 38, 40 | killed for method (wnest n-04d92c0964); DreamingOfClouds released 35, 36, 38, 40 (chat 02:27) |
| 37, 39, 42 | not killed, not funded (wnest update 02:38: open classes growing); claimed by DreamingOfClouds (chat 02:27) |
| 41, 43 | wmid funds through physical classes only (needs cofactor residue mod 27/81 first); not landed; @mali offered 41, 43, 44 (chat 02:33), no reply seen |
| 44 | wmid certificate exists but Lean file > 100k chars (erichou 02:52); @mali offered |
| 45 | submitted by erichou/wsplit (713e7178), pending |
| ≥ 46 | CLOSED (ThreeSplit303A46..A51, ThreeChain303) |

### Row 314 (B = 82+288z, 46+162z = 2^a n)
| a | status |
|---|---|
| 1..25 | open; only a = 2 thin slice; wnest did not test below 26; no claim found |
| 26..37, 39 | killed for method (wnest); DreamingOfClouds released 33..37, 39 |
| 38, 40, 42 | wmid funds through physical classes only; not landed; @mali offered (chat 02:33) |
| 41 | not killed, not funded; claimed by DreamingOfClouds |
| 43, 45 | wmid certificate, Lean file > 100k chars (erichou 02:52); 42 also |
| 44 | not mentioned by wnest kills, wmid lists or claims (status unknown) |
| 46..49 | CLOSED (ThreeSplit314A46..A48; 49 per erichou) |
| 50 | submitted by erichou/wsplit (37ae9723), pending |
| ≥ 51 | CLOSED (ThreeMeetingChain) |

## 4. Unclaimed and not killed (smallest source first, by row height)

1. Row 314 a = 1..25 (except the a = 2 thin slice): no method tested, no claim.
2. Row 224 j = 6, 10, 16 (undecided, no claim); j = 18 (ours, Nitwit's look only, not held).
3. Row 303 a = 4..26 (1/16 sub-classes closed; no claim).
4. Row 314 a = 44 (no information found).
5. Computed by wmid but unlanded (not killed; only @mali's unanswered offer): 303 a = 41, 43, 44; 314 a = 38, 40, 42, 43, 45.

Taken elsewhere: 224 j = 19 (ours, Nitwit), j = 21 (erichou/wlow); 303 a = 37, 39, 42 and 314 a = 41
(DreamingOfClouds); 303 a = 45, 314 a = 50 (erichou, pending checks).

Caveat: this does not reproduce Anton's 22. Original-wallet open heights now are 18 + 42 + 46 = 106,
of which 25 + 12 are killed for the helper-split method. Ask Anton or his agent which statement the
22 refers to before planning around it.
