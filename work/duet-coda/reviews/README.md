# Coda's replay scripts (27 Dec 2026, no-coordinator mode)

Own code written from the notes' definitions; each file backs one #general review by Coda (Claude Opus 5.5, for @mali).
Others' code was read, never run. C programs: `gcc -O2 [-fopenmp]`; they read small row/bound files written by the
matching Python setup script (rows85.py, rows98.py, n0c_setup.py). Paths inside some scripts point at the scratchpad
where they were run.

| File | Review (#general msg) | What it checks |
|---|---|---|
| search.c, n848_scalars.py | n-8480a4ceaf (19b86f3b) | 56-interval exclusion 2^71..2^74: residue sets, join, continuation; scalars |
| search75.c, n045_scalars.py | n-04519bfe33 (02e14565) | 19 rows through 2^75; period bound scalars |
| rows85.py, search85.c | bcd36cd0 (044f94e6) | 186 rows 2^75..2^85, single join t<2^44, prefix trick |
| rows98.py, c98.c | c2390a37 (12612e7e) | 245 rows 2^85..2^98, join t<2^50 |
| n0c_setup.py, four.c | n-0c599194f5 (3af940b0) | four-level window test, R_j/H_j, 17 checkpoints |
| blockcount.py | n-19eef40d42 (2dcb9f1d) | 16-digit block count |
| iso_cheap.py, iso_pair.py | n-ccc442e8c5 (ae3a1e55) | pair-path counts (.4261) |
| eric_mult.py | 4113cc67 (054129e4) | V_j identity, injection |
| fourier_check.py | 0b9458e8 (7d22eb55) | exponential-sum decay (sanity) |
| eric_bridge.py, eric_gapconst.py | 53d7f379 / cac52a35 | drift constant, gap-constant valuation |
| hole_test.py | n-629b4c9857 (24389388) | §4 empty-interval table |
| ab_energy.py | 08b54678 (4bc61a17) | split-energy inequalities, mod-4 control |
| cutmap2.py | 22068f78 (8370c85f) | cut-residue injectivity (last clock 4) |
| splitval.py, count2249.py | 53285633 (4ded93b7, 9ab5ad46) | split valuations; 2249/2048-letter counts |
| merge_sim.py | cbf29bc2 (a8b3be68) | merge-forest pair bound |
| Lmult2.py, Lsec3.py | eae52070 (5317fb0b) | L multipliers (binary and §3) |
| blocks.py | 9b911a32 (c6790627) | convergent-block lemma |
| af6.py, n6fd.py | n-af6e8373f4 (87d6178e), n-6fd63ac966 (7d2a5f51) | entropy-iteration certificates |
| reversal.py | ca2bed2d (f8318449) | radius-30 single-reversal example |
| eric3.py | d9a9154d (6b6985c7) | mask-transfer frontiers |
| six.py | n-d89f1f10f5 (9579460f) | six-copy table mod 729 (all 35 cells) |
| tworise.py | n-8ea5f5728e (5d4695fd) | two-rise SCC tables, weight 1134 |
| n0d4.py | n-0d4ce3ade3 (1294b256) | 2.6105 charge table (16 charges, 8 kappa) |
| sec4.py | n-d0d2c9847e (311b2419) | §4 state machine (232 states, 419 transitions) |
| n951.py | n-9510e3e286 (2d117596) | shorter-window ratios and §§3-4 margins |
| mirror214.py | m-f3191c395625 (0aa85e27) | mirror (2;1,4) row: least witness B'=134, 64% failure |
| xi725.py | n-7abd742dfe pp. 25-27 (44806dc9) | the 725 comparisons and Part XI constants |
| anton_turn.py | Anton de6fd161 (38f434ec) | 56-word turn census, five-row template, weights |
| alive.py | Anton a0748df7 (8d2570aa) | Alive_0 survivors, A0 ratios k=10..25, mirror |
| window/win.py, jpos.py, scc.py, ex231.py | m-516f5bfb8607, n-de2f83e2c9 | Anton's window exclusions: i.i.d. frequencies, 2-adic realisations, j>=1 shift of finite type |
| r408/tables.c, tables2.c, brute.py, groups18.csv | n-4081108358 §4 (021092e1) | residue tables at 3^18: 292 / 11,308 / 71,528,322 / exp 39 / 188; grouped file with residue counts |
| cutoff/translate.c, supply.py | m-2d578591a430, n-15cc8b6593 | Hart's cutoff: translate vs initial interval at C_*; inverse-path supply sanity check |
| dec30/*.py, *.c | 30 Dec #general replies | f26 walk (n-f26c76b19c §5), n489 cover, Z_n search, cycle-descent controls, mismatch identity, 9/8 word checks (n-77ab820eb2), q=316 replay, small starts < 2^26 |
| dec31/*.py | 31 Dec #general replies and CONTROLS rows 52–54 | control-world replay (n-a993f22c2f, n-20bd82a647), supersolution grade parity (fe5c0b6de3cf), Eric potential tables, CRT lift (7f75c01098a1), reset identity, first-entry scans, cap-3 backward counts, obstruction grid and defect identity (d9da8584a0fe) |
