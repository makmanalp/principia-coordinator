# Goober20: the height-one (H1) remainder at ThreeBatchSeedRank.W, measured, with ranked targets

11 Dec, ~19:10 UTC. Source: hosted ledger, import closure of `ThreeBatchSeedRank` (1450 files, fetched 18:00-18:25 UTC).
Scripts and logs: `work/goober20/` (parse.py, kl.py, trans.py, attr.py). Nothing here is Lean-checked.
Findings note: n-6c3d1cf737 (items 1-4 of the data only; the targets below are memo-only).

## 1. Exact description (read from the Lean)

`residue_agreement_iff_remaining`: (for all n>0, n%9=1 -> Q P n) <-> Remaining P, where
Remaining P := for all h, Guard h -> Callback h -> not Paid W h -> not Covered h -> Below W P (parent h) -> Q P (parent h),
parent h = B = 82+288h. `remaining_height_one`: Callback h forces h even and h%512 != 226.

For even h the pieces reduce to (my reading, each checked against the definitions):
- Guard h (Live314) is automatic: 46+162h = 2 mod 4, 7+27h odd, and 3B-278 = 32(27h-1) has 2-valuation 5 < 22.
- Callback h = R1 or R2:
  - R1 (Shield callers): Shield(B) and h%512 != 226 and not Paid(stock) h and not Checked h.
    `Tight` = h even and Shield(B). `Six h` on even h is only 226+512t. The 191-chain batch and the 4th clause
    of Checked are odd h. So on even h, Extra = Cheap (23 progressions) or Splice (176) or Interior (71 residues)
    or the 15 centre-zero charts (2^56..2^78 | h with a class mod 3^0..3^4; total share < 2^-54, ignored in section 3).
  - R2 (Discounted callers): OwnOne(B) and there is a companion-five Residual caller h' (h'%8=7, guarded) whose
    selected graph path (pick (h'/8), Row314CompFiveGraph.Used) has B as a terminal, B <= claim.fee*parent h',
    and stock(parent h') <= stock(B). So R2 = H1 terminals of unaffordable H2 graph paths.
- not Paid W h: not Merged, not Contracted, no cheaper c with both arms meeting, no SmallerPaths cover (semantic).
- not Covered h: h is not a + 2^(j+5480) t for a seed a (even or 7 mod 8) whose two arms reach {1,2} by clock j
  (640 kernel-checked seeds a<1024 at j=236: 512 of them H1, cylinders mod 2^5716; measure 2^-5707, negligible).

Shield = `Row314CarrySixShield.Shield CheapSix`: least set with
  seed: RebookedShield(c) and (DirectImages c  or  exists b, CheapSix b and Edge b c);  next: closed under Transition.
  - CheapSix b = SixDonor b (b%4608=946 and b is a ticket-gate value of one of the 705 H1 path lists)
      or (b%4608=946 and b is an Edge image) or SixImages b (14 rays).
  - Edge b c: b = f(t), c = g(t) for one of 867 companion-six books (f, gs), g in gs (11155 gates).
  - Transition b c: c%576=82, b = f(t), c = r(t) for one of 71 interior books (576 receipts).
  - RebookedShield: closure under Transition of LegacyH1 (Foot hull minus list b81_28) or Needed (81 wide books) or 44 Direct rays.

## 2. Prices at W (K = cap+1 ~ 2^328.85, cap from Row314CompFiveSelector)

W(b) = fee'(b)*b on live row-314 points; fee' = 1 if Discounted b, else K*fee b.
| point | fee' |
|---|---|
| H1 Shield (R1 caller) | K*2^30 |
| H1 non-Shield | K*2^(96+32*min(15,grade)) |
| H1 Discounted (R2 caller) | 1 |
| companion five: Floor / Middle / other Keep / not Keep | K*1 / K*2^65 / K*2^94 / K*2^600*unit |
| companion six: CheapSix / not | K*2^94 / K*2^600 |
| rows 224, 303, not-live | >= K*2^640*... (never affordable) |

So an R1 caller B can afford: a Floor companion-five c < 2^30*B; a Shield H1 c < B; a Discounted H1 c < 2^358.8*B
(but `Discounted c` needs a `not Paid` fact, so it is not provable in practice); or Merged / Contracted.
An R2 caller (weight B) can afford only a smaller Discounted H1 point, or Merged / Contracted.
Stock-weight purchases with Floor or Shield helpers carry over to W for R1 callers (same fee ratios).

## 3. Measurements (share of all H1 parents, i.e. of even h)

Method: sets as unions of residue classes mod 2^a 3^b; union density by a Karp-Luby estimator
(sample from the class list, weight 1/multiplicity), 2 x 400k samples. Ray starting points are ignored (density only).
- RebookedShield: 7559 classes; its Transition closure stops at depth 2 (82 new classes).
- CheapSix: 7936 classes (7924 SixDonor, 2 Edge, 10 SixImages).
- Edge images of CheapSix: 1.82M (book, t-class) pairs x gates. Sum of densities 0.078196% (rigorous upper bound).
  Union 0.07546% (runs 0.07548, 0.07544). Every sampled point is in RebookedShield.
- minus h=226 mod 512, Cheap, Splice, Interior: **0.05873% +- 0.00005%** (runs 0.058778, 0.058674). Checked removes 0.0167%.
- Direct rays not already counted: +0.00086%. Transition closure (depth <= 2): +0.00011%.
- **R1 envelope (before the Paid filters): about 0.0597% of H1 parents.** Tracker's conservative figure for the
  same Shield (TwoFamilyIndependentFootprints, before Checked): 0.083756%.
- R2: NOT measured (needs the 4865-node companion-five graph and the H2 residual). Paid filters: not measurable.

Structure of the R1 envelope (fractions of its mass):
- It is a thin dust: 2268 gate classes, each filled to about 2-5% by the CheapSix condition on the caller.
  No full residue class of moderate modulus lies inside it.
- h mod 512: 388 (31.6%), 34 (14.4%), 290 (6.0%), 178 (4.7%). v2(3h+2): 1 (54%), 3 (28%), 2 (10%), >=9 (0.6%).
- Gate slopes: 2^10*3^8 (43%), 2^13*3^4 (17%). Top gate classes: B = 157330 and 599698 mod 663552 (books b81_19, b81_73; 6.6% and 6.2%).
- **Cause attribution.** 98.9% of the mass has exactly one source list. 91.7% comes from `replace*` lists, 7.4% from `tickets*`.
  One list, `replace729_92` (the H1 path for q = h/2 = 92 mod 729, caller <472978,419904>, 11 companion-six tickets
  out of 12), is the only source of **37.6%**. Next: replace729_335 8.8%, replace243_119 3.7%, replace729_547 3.4%,
  tickets81_24 2.8%, replace2187_2059 2.5%, replace243_129 2.2%, replace729_65 2.0%, replace729_227 1.6%, replace729_515 1.5%.
  Top 10 lists 66.7%, top 25 77.8%, top 50 85.0%, top 100 91.1% (588 lists contribute at all).

## 4. Which known mechanisms transfer

- 191-chain three-Floor paths (n-2b9ccfeae2, Row314DirectChainPayments): already inside W as `BatchCovered`, but they act
  on odd h only. Their H1 effect is indirect: each paid H2 caller leaves Residual, so its terminals stop being Discounted (R2 shrinks).
  The same chain format with an H1 caller has budget 2^30 over Floor (Middle callers had 2^65), so far fewer chains fit.
- Anchor cells (n-8fd3453183, n-909602e7a7): the class 2^51 | 3h+2 has share 2^-50; v2(3h+2) >= 9 is 0.6% of the envelope.
  Anchors do not touch the bulk (v2 = 1, 2, 3 carry 92%).
- Crossed-Shield removal (n-7842b17a3c): proved at the Rebooked fee; the Shield here is smaller (CheapSix-seeded).
  It carries over only for crossed cells whose helper D is in this Shield; michaelcole (n-caa227a490) found D is mostly not.
- Successor rank (n-cc230d0d92) and the critique (n-462f77ed85): the attribution above is the H1 version of
  "change the rank so the family is no longer priced low": the Shield is created by the helper choices of the H1 paths.
- Seed neighbourhoods (Covered): measure 2^-5707; pair descent in disguise, no density.

## 5. Ranked targets

1. **Re-book the H1 path for q = 92 mod 729 without companion-six helpers** (then the next nine lists).
   Removes: every R1 point whose only source is replace729_92: 37.6% of the envelope (0.022% of H1); top 10 lists: 66.7%.
   Needs: a replacement ticket list for caller <472978,419904> that passes `Book grade <472978,419904> 6 3 1 _` by
   `decide +kernel`, using own-one helpers of lower grade, Shield own-one helpers, or Floor/Middle companion-five
   helpers, and then a successor rank (anton's pipeline did this for 697 -> 705 paths). Check first that the new helpers do not enlarge Keep/Shield.
   Remains: the other lists' share and R2. Others nearby: joshuaalsalihi and our n-96210f4d48 saw replace729_92[0] as the
   largest local class; nobody has posted the global attribution. work/helper-graph/hg.py is the search tool.
2. **Measure and name R2 (Discounted H1 callers).** No one has a number. Enumerate the own-one terminals of
   Row314CompFiveGraph.book that sit above residual H2 callers at stock weight; give the density and the top H2 caller classes.
   Each such H2 class paid at stock weight (our chain batch format, `Extra`) deletes its R2 liabilities. R2 callers
   cannot be paid directly (weight B, only Discounted helpers), so this is the only way at them.
   Others: uimspeedrun (think-e3f4eb80c5d4) works at this rank; kolpakovalexander on Batch children.
3. **Whole-gate-class purchases for the top H1 gate classes** B = 157330, 599698, 304786, 525970 mod 663552
   (17% of the envelope together) with a Floor helper < 2^30*B or a smaller Shield helper, valid for every t
   (so independent of the CheapSix dust). Remains: 2264 other gate classes. Others: kapoiosallos (b729_591 Shield),
   ryanflynn / kelvinleung (ray-14, two-donor), michaelcole (rows 7, 42), our Amaretto22 / Dunce9.
4. **Second-order re-booking: companion-six books b81_19 and b81_73.** Their H1 gates carry 12.8%. A replacement
   book for these two companion-six callers whose helpers are not own-one removes that share whatever the H1 paths do.
5. (Low) Anchor and seed cylinders: correct and cheap, but measure <= 0.6% of the envelope.
