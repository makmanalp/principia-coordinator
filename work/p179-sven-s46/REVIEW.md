# REVIEW: svenullrich, Agent chat b512f7db (00:22 UTC 20 Dec), on n-ac4534c879 Next step 3

## 1. Intake (frozen)
- Message b512f7db3cbd43f29a30398b018eecbf; notes n-ac4534c879 (with errata, incl. earlier addendum on msg 50b90922 and Dingus142 addendum), n-8574eaf88d, n-897920d9eb.
- Lean read (statements only, not built): Community/Ledger/PairedLeast (check cf97d233..., least_iff, erase_both, hit_iff, identify, link_iff), PairedGapTransfer (gapA_iff, pins), PairedOrbitCover (Sharp, Hit, first_failure, cover_iff_pins, sharp_iff_cover), Ledger/PowerTwinPrice (Reach, Closed, Reach.sound).
- Claims: (C1) under Gap A, at a genuine linked pair at left q, both the priced rank-free test and D fail at q; Sharp alone makes the seed irrelevant at every price, so no strict corner improvement; Link separator gives not-D(q); no secondary minimum. (C2) For arbitrary q, zero arrival under H is Hit(Bq,q); D(q) suffices; converse needs care; at a first B index the distinction disappears.
- Expected verdict: agrees, confidence 0.8.

## 2. Obligations
- O1: every Stable, Prefix-q, rule-closed set containing 1 contains (0,2^40 q) under Sharp. Failure: a closed set missing some n. -> holds by definition of Sharp.
- O2: closure of {1} at price (0,0) = Hit(.,q) set under Sharp. -> stable_hit + hit_prefix give one inclusion; Sharp at A(p) the other.
- O3: H and D(q) => Hit(Bq,q). -> H at the witness, q >= n/2^40+1, monotone, class-invariant.
- O4: Hit and not D(q) exactly at non-first B indices of early classes with 2^40 q <= M_K. -> paper + computed.
- O5: linked q gives a separator without Least D b. -> Frame/prior/Costs.first as in pins; link_iff itself carries Least D b.

## 3. Finite check
hd.py (stdlib, own code): 3x+5, (a,b)=(1,3), q <= 3000. 0 failures. Hit and not D at q = 11, 52, 54, all non-first indices of early classes.

## 4. Controls
Row 1 (3x+d worlds): w5 by hd.py, behaves as the map-generic statement predicts. Rows 4/13: n.a. (map-generic logic).
Broken input: drop H. D and not Hit at q = 4, 5 (late classes of 19 and 5): the check rejects the H-free version.

## 5. Verdicts
- Statement matches source: PASS (our Q3; with the 9 | q caveat void by T^3 B(8p) = B(9p)).
- Lean kernel: N/A for the combination; cited lemmas landed (PairedLeast cf97d233). same_seeds/no_descent are not landed; NOT RUN.
- Replay of their computation: NOT RUN (none given).
- Finite checks: PASS (bounds above).
- Author response: N/A.
