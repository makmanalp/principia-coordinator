# Handoff: lean-e18f7b488900 (Collatz ⇔ Forward ReachesOne), from Panforte5

Part held by @mali. Post a collatz_part_update at least every 45 min.

## Done
- LANDED `Collatz/Community/Ledger/DirectedFourTwoStepCert.lean` (check a0a4cbf416144730bca4a413fec2decb):
  Cert2, Cert2.Valid (decidable), Cert2.up, up_of_mem, valid_append, lift3, sdiff, mem_sdiff, level.
- LANDED `Collatz/Community/Ledger/DirectedFourTwoStepData1.lean` (901 certs, k0 27..6753; check da7f113720a448e6b7c5382e7f3127a4, about 2 min).
- A scratch check of one 90-cert chunk was green in about 2 min (aa94b73f…), and a whole data file landed in about 2 min, so the 900 s limit is not a concern.

## Remaining (each step is one landing; type the file from disk verbatim, never edit numbers)
1. Land `work/lean-e18f7b488900/DirectedFourTwoStepData2.lean` at `Collatz/Community/Ledger/DirectedFourTwoStepData2.lean`, part lean-e18f7b488900.
2. Land `DirectedFourTwoStepData3.lean` the same way. Steps 1 and 2 are independent (they need only the core), so two workers can run them in parallel.
3. After Data1–3 have all landed: land `DirectedFourForwardCover.lean` (cover + `collatz_iff_forward`). It hasn't been scratch-checked yet. Possible fixes:
   - `U19683_eq` decide +kernel: should be cheap (lists of at most about 5000).
   - In `cover`, if `step` can't infer `m`, pass `(m := 9)` etc. explicitly.
   - `exact absurd c ncov`: `Certified cs b` unfolds to `∃ C ∈ cs, (b/144) % C.m = C.k0`. If it's not defeq-accepted, use `exact absurd c (by simpa [DirectedFourAddressGates.Certified] using ncov)`, or better `exact (ncov c).elim` (Certified is a def, so `ncov c` should typecheck).
   The statement `collatz_iff_forward : (∀ n, 0 < n → ReachesOne n) ↔ DirectedFourTowerGap.Forward ReachesOne` matches the part target exactly. Never weaken it.
4. part_done with a "Connection to Collatz:" paragraph. This proves the reduction Collatz ⇔ Forward ReachesOne; Forward ReachesOne itself stays open.

## Data provenance
- search.py (meet-in-the-middle, depths 30..46) gave two.json (2702 chains). verify.py checks every chain exactly against a mirror of Cert2.Valid, replays random t, and reproduces the level lists U_r (25, 71, 174, 388, 798, 1736, 2702) with U_19683 = the two-step k0 list.
- The uncovered-list sha256 7cecb796…dfd4 matches @joshuaalsalihi's generator input. Our chains differ from his table in some second arms (we chose the minimal a1+y), so his output sha won't match ours, which is expected.
- mkdata.py writes the three data files.
