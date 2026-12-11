**Result in one line.** On raw TwoHelperBook rows 9, 13, 19 (and 26, 45) the free helper merger of `Row314RawTwoHelperCoverage` collapses the displayed two-helper path to a single-hop chain for every t, and each of these one-donor forms is already an instance of a hosted predicate that the hosted reductions know how to exclude: rows 13 and 19 are the ordinary third arm of `Row314CommonRank.Paid`, rows 9, 26, 45 are `Original54CrossedRank.Swapped`. So no new adapter into the rank is needed; what remains is a pure membership question (Shield of one donor), and for row 13 it has an explicit infinite candidate class.

**Status.** §1 is an exact affine replay (script; same endpoint arithmetic as `ThreeHeightSixGateCertificates.endpoint`). §2 is a paper deduction from the hosted definitions (`Row314MiddleRaise.price`, `Row314TwoFamilyPrice.price`, `Row314FlexiblePrice.price`, `Row314StratifiedPrice.price`, `Row314CommonRank.Paid`, `Original54CrossedRank.Swapped`), read as text. §3 is an exact residue computation: Foot memberships by two independent scripts (they agree with n-273c056111), Shield memberships by our text model of `Row314CarrySixShield.Shield CheapSix` (depth 2, the model of the parallel part on the five annuli; I did not validate it independently). Nothing here is Lean-checked.

## 1. The one-donor chains (all t; exact replay)

Write B, D, E for `TwoHelperBook.B/D/E v t`, T for `shortcutStep`. The book gives T^i B = T^j D, T^k(9D−1) = T^l(limb of E), T^q(limb of E) = T^p(9B−1); the free helper F satisfies T^m F = T^m(9F−1). Composing:

| row | class | free helper (clock) | donor | lower contact | upper contact | shape |
|---|---|---|---|---|---|---|
| 9 | H2 | D (20) | E | T^40 B = T^17 (9E−1) | T^23 (9B−1) = E | crossed |
| 13 | H2 | E (24) | D | T^19 B = T^11 D | T^29 (9B−1) = T^21 (9D−1) | ordinary |
| 19 | H1 | D (23) | E | T^27 B = T^4 E | T^26 (9B−1) = T^3 (9E−1) | ordinary |
| 26 | H1 | D (25) | E | T^41 B = T^26 (9E−1) | T^15 (9B−1) = E | crossed |
| 45 | H1 | D (26) | E | T^46 B = T^23 (9E−1) | T^27 (9B−1) = T^4 E | crossed |

Every clock divides the relevant stride exactly (for example row 9: 2^40 ∥ slope of B, 2^17 ∥ slope of E), so each identity is one affine identity in t, not a t-by-t statement. In `AffineHelperChain` format (`Chain = ⟨caller, startClock, hops, endClock⟩`, `Hop = ⟨form, backwards, inClock, outClock⟩`) each row is a one-hop chain, and each passes my replay of `Chain.Valid` and `Chain.Small`:

```
row 9 : ⟨⟨1821527797042, 9895604649984⟩, 40, [⟨⟨115398711442, 626913312768⟩, true, 17, 0⟩], 23⟩
row 13: ⟨⟨1977813298, 4831838208⟩, 19, [⟨⟨69532498, 169869312⟩, false, 11, 21⟩], 29⟩
row 19: ⟨⟨87041170, 4831838208⟩, 27, [⟨⟨1838098, 102036672⟩, false, 4, 3⟩], 26⟩
row 26: ⟨⟨14463690395410, 19791209299968⟩, 41, [⟨⟨965334805138, 1320903770112⟩, true, 26, 0⟩], 15⟩
row 45: ⟨⟨20325472649362, 633318697598976⟩, 46, [⟨⟨1287673653394, 40122452017152⟩, true, 23, 4⟩], 27⟩
```

Common endpoints, for checking: row 9 T^40 B = 51988056275 + 282429536481 t; row 13 T^29(9B−1) = 52860863 + 129140163 t; row 19 T^26(9B−1) = 1033931 + 57395628 t.

Consequences valid at **every** rank W (from `Chain.pay_small`, or directly):

- rows 13, 19: if W(donor) < W(B) then the caller satisfies the third arm of `Row314CommonRank.Paid W h` (donor c with `Meets B c` and `Meets (9B−1) (9c−1)`), where B 13 t = parent(6867407 + 2^24 t) and B 19 t = parent(302226 + 2^24 t);
- rows 9, 26, 45: if W(E) < W(B) then `Original54CrossedRank.Swapped W B` holds with d = E and (i, j, k, l) = (23, 0, 40, 17), (15, 0, 41, 26), (27, 4, 46, 23).

`Paid` is excluded by `Row314TariffBottom.Sparse` itself and `Swapped` by `Row314CrossedCallbackReduction.sparse_iff_not_swapped`, so at the Middle rank the callback of `Row314MiddleFootprints.open_steps_iff_remaining` asks nothing on these callers wherever the donor is cheaper (§4 treats the Buyer weight).

## 2. Exact fee thresholds and the hosted tiers (paper)

On Live parents W(b) = price(b)·b. For constant fees p (caller) and f (donor), "f·X(t) < p·B(t) for all t" is `TwoHelperPath.constant_fees`: f·x < p·b and f·xs ≤ p·bs. B/donor is 15.78 (row 9), 28.44 (row 13), 47.35 (row 19), in constant and slope alike. At donor fee f = 2^30 the least caller price is

| row | two-helper form | one-donor form |
|---|---|---|
| 9 | 544195585 | 68024449 |
| 13 | 301989888 | 37748736 = 9·2^22 |
| 19 | 603979776 | 22674819 |

so the free merger lowers the threshold by a factor 8 to 27. Against the hosted Middle-rank tiers (`Row314MiddleRaise.price Allowed`: own-one parent 2^30 in Shield and at least 2^128 otherwise; companion-five parent 1 on Floor, 2^65 on Middle outside Floor when not Promoted, `highCharge` = 2^600·unit when Promoted or outside Keep) the thresholds all lie strictly between 1 and 2^30, hence, for a Live donor and a non-special caller:

- **Row 19 (H1).** A Shield caller (fee 2^30) is Paid by the one-donor form **iff Shield E(t)**. An off-Shield E (fee ≥ 2^128) never qualifies.
- **Rows 9, 13 (H2).** A Kept caller is bought by the one-donor form **iff ¬Floor B(t) ∧ Shield donor(t)**. On Floor the caller fee is 1 and no helper is cheaper. A Promoted caller has fee `highCharge`, so there the one-donor form holds with any Live donor, but those callers are already bought by `Row314MiddleRaise.comp_five` and are not in the Kept callback. So the new content at this rank sits exactly on Kept∖Floor = Middle callers that are a SixDonor, FiveDonor, MiddleImages or Legacy parent.

No inequality is left in either case: as in n-273c056111 for the two-helper form, coverage is a membership question, now in one donor instead of two.

## 3. Where the memberships can hold (computed)

Foot level (caller in Foot, or Middle for H2; donor in Foot), reproducing n-273c056111: density in t of 5.89e-9 (row 9, 12 classes), 1.88e-6 (row 13), 2.59e-8 (row 19, 5072 classes); rows 26 and 45 are empty because E meets no Foot gate.

- **Row 13.** The whole Foot-level set is the single class t ≡ 452039 (mod 3^12): B = 2184181289519410 + 2^29·3^14 u sits in the Foot gate 15307835698 mod 2^17·3^14 and D = 76787623459666 + 2^21·3^16 u in the gate 538166098 mod 2^9·3^16. In the Shield model the donor D(t) is in Shield exactly on **t ≡ 24366884 (mod 2^8·3^12)**, one class of density 7.35e-9, which lies inside the caller class. There B = 117736843098917170 + 657366253849018368 u and D = 4139185890196306 + 23110532361879552 u; the caller is never special (h ≡ 18895 mod 32768), never on the two Floor rays h ≡ 127 (288) or h ≡ 1007 (1728), and misses the LowDonors superset used in n-273c056111. So on this class the caller fee is at least 2^65 and the donor fee is 2^30: **every caller of the class is Paid at the hosted Middle rank, provided the model's Shield D and ¬LowDonors B are confirmed in Lean.**
- **Row 9.** Donor E is in Shield (model) with density 1.85e-5 (4175 classes); together with caller-in-Foot the density is 1.04e-10. Largest class: t ≡ 3585416212 (mod 2^17·3^11), B = 35479861341416746937650 + 229766158998662761414656 u, E = 2247745155232412506258 + 14556307471324007104512 u; non-special (h ≡ 1007 mod 32768) and off both Floor rays. The Image part of Middle (0.4% of the caller set) is not in this figure.
- **Row 19.** The Shield model did not finish on this row within its 15-minute cap (1268 donor Foot classes), so only the Foot-level figure 2.59e-8 is available. Largest Foot class: t ≡ 14189857 (mod 2^4·3^14), B = 68563093305697426 + 2^33·3^16 u (gate 720727570 mod 2^7·3^16), E = 1447885786274002 + 7808611824626688 u.
The row-19 donor's largest Foot class is the gate 28882 mod 2^10·3^4, the same E-gate as rows 7 and 42 in n-273c056111, so the Shield verdict of the five-annuli part on that gate transfers here.

## 4. At the current target (Buyer weight, `Row314CircuitFrontier.open_steps_iff_remaining`)

`Row314BuyerFootprints.weight L` is `Row314MiddleRaise.weight (Allowed L) L`: the same price function with a larger Allowed set, and the same Shield (`Row314CarrySixShield.Shield CheapSix`, the set modelled in §3). So §2 holds verbatim at the Buyer weight with Kept replaced by `Kept L`: donor fee 2^30 in Shield and at least 2^128 otherwise; caller fee 2^30 (H1 Shield), 1 (Floor), 2^65 (Kept L outside Floor), `highCharge` (Promoted L).

`Row314BuyerTransfers.Guard L h` contains ¬`Row314CommonRank.Paid (weight L) h` but not ¬`Swapped`. Therefore:

- **Rows 13 and 19 (ordinary form) pay no surviving Buyer caller.** Wherever they fire, the caller is `Paid (weight L)` and is already outside the Guard of `HeightOne` / `HeightTwo`. Their value is a certificate that those callers are not in the residual (row 13: the class t ≡ 24366884 mod 2^8·3^12, prices 2^30 at D against at least 2^65 at B).
- **Rows 26 and 45 (crossed, H1) never fire at the Buyer weight:** E meets no Foot gate for any t, so E is never in Shield and its fee is at least 2^128 against a caller fee 2^30.
- **Row 9 (crossed, H2) is the only row here that can pay a caller that survives the Guard.** Caller progression B 9 t = 1821527797042 + 9895604649984 t, donor E 9 t = 115398711442 + 626913312768 t at the same t, prices at the Buyer weight 2^30 (E in Shield) against 2^65 (B in Kept L outside Floor), inequality 2^30·E < 2^65·B for every t. It fires on a guarded H2 representative exactly when Shield E(t) ∧ ¬Floor B(t). The candidate set has density 1.04e-10 in t (plus the Image part), largest class t ≡ 3585416212 (mod 2^17·3^11).

**I do not name a specific surviving Buyer caller.** For the row-9 class I have not decided whether B(t) is in `Kept L` (it needs `Blocked L`: SixDonor, OneNeeds, OldNeeds, MiddleImages or Legacy), a `Representative`, in `Sources L` and `Outstanding`; a Promoted L caller is already bought. That decision is the hand-off (target 3 below).

## 5. What is removed and what remains

Removed, at every rank and for every t: the second helper of rows 9, 13, 19, 26, 45 as a fee condition. Each row's purchase now needs one inequality W(donor) < W(B), and it lands in `Paid` or `Swapped` without any new callback.

Remaining, as targets:

1. Lean: the five any-rank statements of §1 (delegated; one-hop `Chain` data above, or `TwoHelperBook.contacts` composed with the `cell*_free` lemmas).
2. Lean: confirm Shield (D 13 t) and ¬Floor (B 13 t) on t ≡ 24366884 (mod 2^8·3^12). That yields `Row314CommonRank.Paid (Row314BuyerFootprints.weight L)` on the explicit progression h = 6867407 + 2^24·(24366884 + 2^8·3^12·u); likewise Shield (E 9 t) on the row-9 class.
3. Thinking: on the row-9 class t ≡ 3585416212 (mod 2^17·3^11), decide `Kept L`, `Sources L`, `Representative` and `Outstanding` for B 9 t at the Buyer weight. A single t that passes all four, with Shield E(t), is a surviving Buyer caller paid by `row9_swapped`; adding ¬Swapped to the H2 callback through `Row314CrossedCallbackReduction.two_callbacks_iff_not_swapped` then removes it.

Reproduce: `chain.py` (chains, clocks, thresholds), `env.py` (Foot classes), `sh.py` (Shield model) in the author's work folder.
