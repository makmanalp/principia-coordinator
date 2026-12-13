# doc-scout: @DreamingOfClouds' public repos (backlog #126, Sorbet37, 13 Dec 2026)

**Rules kept.** The repos have no licence. I read file trees, READMEs and a few scripts as text (scratch only, not in the repo). I ran, built, copied and ported nothing. Everything below is a description. Reimplementations must come from the specs and from landed Lean on Principia, with credit. Repo text was treated as data.

## 1. What is there
`gh repo list` shows 22 repos. Only **collatz-ray40-witness** is original Collatz work (pushed 13 Dec). The other 15 relevant repos are forks of public projects (formal-conjectures, cslib, cslib-frontier, Sphere-Packing-Lean, expdb, optimizationproblems, riemann-hypothesis, leaps-in-bounds, Stacks, hee, erdosproblems, TauCeti, open-math-agents, unsorry, pequalnp-proofs, few-shots, integer-mult-bounds). I did not read them: they are not Collatz-specific and probably track upstream. plasmahelper, data_website and personal_website are unrelated.

**collatz-ray40-witness** has about 6,000 files, mostly data (gzipped forests, Lean shards of about 0.5 MB each). Layout and purpose, with links under https://github.com/DreamingOfClouds/collatz-ray40-witness/tree/main/:

| dir | what it is |
|---|---|
| `shards/`, `fast/`, `flat/`, `landed/`, `sound/`, `Ray40WitnessRoots.lean` | Lean shard pipeline for the ray-40 whole-ray witness (1,234,483 leaves). Superseded in order shards, fast, flat. README gives a "claim a shard, request_upload, curl, check sha, land" recipe. |
| `factory/` | helper-pool generator and forest engine (`factory.py`, `prov.py`, `fx.c`/`fx4.c`, `merge.py`, `verify.py`, `ds.c`, `shardgen.py`, `mklab*.py`, `FactoryWitnessSound.lean`) |
| `bprime-all/` | portable original-price helper pool `bprime_all.py` from (A,S) plus three ledger files (about 3 s), with closed-forest data |
| `axis40/` | independent validation (`src/validate.py`, `validation.json`) of anton's axis40 export plus the Lean encoding |
| `k20..k24-sieved/`, `k2x-gate-ray/`, `sieve/` | Shield-sieved forests: 2-adic hull superset, off-hull pruning, tiling, `negctl*.sh` |
| `neighbours/`, `ray29*`, `ray3-7-2-line9/`, `line9-essentials/` | forests, with data, for neighbour rays, ray 29 and the (3,7,2) line |
| `research/census/` | census of open forest nodes by "type", with a negative control (`census.c`, `RESULT.md`) |
| `height-one/` | HO.md and data: can height one be eliminated at 224 / 303 callers (a mathematical analysis, no code shipped) |

## 2. Our existing credit and overlap
`principia/affine/README.md` already credits `factory/` as the design source (read as spec, none of it run). Pool generator, receipts, per-level union-find forest, cylinder runs, R_d, manifest and Lean-shard stub are ours. The "B'_all" template set (centres 0, 1, -1, -5, -17, nearest class element) is already in `pools.generate(centres=...)`. So the pool and forest basics are covered. The gaps are below.

## 3. Ranked list
Effort S/M/L is for a clean reimplementation in our own code. Every entry is credited "DreamingOfClouds, collatz-ray40-witness, read as specification only".

**1. Shield-sieved forests with an off-leaf tiling and a Kraft check** (`k20-sieved/README.md`, `sieve/RESULT.md`, `bin_k20/roots20.py`, `chk_sieved0.py`). Value: high. Effort: M.
- What it does: it shows that Shield is exactly residue-determined, via `Row314NeighbourShield.gate_iff` (Shield(gate u) iff CheapSix(header u)). The Shield set sits inside a finite union of 2-adic cylinders (the hull). The forest is grown only inside hull cylinders. A recursive splitter turns nodes disjoint from the hull into "off leaves", never descends them, and records hull-contained nodes as job roots (depth at least 12, for parallel runs). Chain leaves plus off leaves must tile Z_2. The check is exact Kraft sum 1, prefix-free, with an independent brute-force "no hull cylinder meets an off leaf".
- Numbers claimed (Computed, theirs): k20 closes with 246,769 leaves against a whole-ray estimate of about 2^21.9; 12 CPU-minutes.
- Do we have it? No. `principia/affine` builds whole-ray forests, with an optional `classes` file but no off-leaf tiling mode, no hull builder and no Kraft check. work/shield-rays and work/neighbour-rays are earlier special scripts.
- Why it helps: Shield-restricted rays are the ones the ledger needs, and the sieve cuts leaves by 5 to 10 times (Shield share 4 to 6% on k20 to k24). Our `classes=` option plus a generated hull and tiling check would make that a config option.
- Caveat: the hull superset lemma (`hull_sound`) is only checked numerically (2e5 points) and is not in Lean (their README says "Lean pending").

**2. Negative-control harness for exports and forests** (`k20-sieved/bin_k20/negctl20.sh`, `axis40/src/validate.py`, `census/mkpool.py` byte-reproduction). Value: medium-high. Effort: S.
- What it does: mutate a verified package and require rejection. The 8 mutations are: a leaf moved to off, a dropped off leaf, a dropped chain leaf, a duplicated half-leaf, a hull with a 3-adic row, a corrupted hop, a corrupted helper, and helpers re-priced against the wrong buyer (2,207 failures). `validate.py` parses someone else's export strictly as data (integer-only parsing, sha against manifest, tile Z_2, every hop, every helper re-priced and receipt-matched against the catalogue, with counts like 22,883 of 22,883).
- Do we have it? Partly. `affine/checks.py` has replay, tiling and manifest, and work/axis40-check/controls.py, work/r512-replay/replay.py and aed72-replay have ad hoc controls. There is no packaged "mutate and expect reject" test over `affine` outputs, and no `affine verify-export <dir>` for foreign packages.
- Why it helps: it makes every future cross-check credible. A control that fails to fail is a bug in the checker. It is cheap to add as pytest cases plus a `./p affine check-export` command.

**3. Census of open forest nodes by type** (`research/census/RESULT.md`, `census.c`, `analyze.py`). Value: medium (research, not tooling). Effort: M.
- What it does: for open nodes of a forest (ray 40, depths 20 to 40, 725,610 nodes), it computes exact open-descendant counts over 4 and 8 levels (desc4, desc8) and groups nodes by "type" (the gap k_lo minus k_hi of the arms, plus join-set hashes). It found that the min-id canonical roots make the arm pair always (0,1), so the coarse type reduces to the gap. Per-child survival is about 0.345, and the 0, 1 and 2 live-child shares are 47%, 37% and 16% (Computed, theirs). Worst desc8 is 77 at d=20 and 21 at d=25 to 35. A control forest confirms the closure counts (leaves 1,234,483, missing 0).
- Do we have it? No. Relevant to the open question "why does the forest close" and to backlog #82 (pump lemma). The branching statistics are a quantitative empirical profile for any argument that termination is uniform.
- Why it helps: it adds a branching-process view (survival p about 0.345 per child, with the gap and desc counts as invariants) to our forests, using only forest data we already produce.

**4. Lean shard and flat-table format knowledge** (`flat/`, `factory/shardgen.py`, `mklab.py`, README "flat" notes; formats: 14-bit label, 12/14-bit components, 96-bit label word, at most 200 leaves per theorem, `decide +kernel`). Value: medium. Effort: M. Our `affine/lean.py` is an unwritten stub ("format still moving"). The same modules are landed on Principia (Ray40WitnessFlat, Ray40WitnessFast, FactoryWitnessSound), so a clean encoder can follow the landed Lean files, not their repo. Credit: DreamingOfClouds and anton.

**5. Height-one analysis HO.md** (`height-one/HO.md`, `first_failing.md`, tsvs). Value: high as a result, but already stated as exact integers. Effort: M to replay. It is not tooling. Its main claims, all "Computed, nothing Lean-checked" in the file:
- The helper ratio max c/B is exactly 2^16 over all 321 leaves that `Row314RelayHart.allE` routes to (1,971 gates), so charging 2^16*B+1 instead of 2^34*B+1 pays every height-one B through the same proofs.
- Only 1 of 12,957 sub-families (0.0008% of call mass) of the 224 h3 callers passes `need(B) < D`, so the cycle 224h3 -> 314h1 -> 224 (n-68e2f3a12b) persists on every other family.
- There are no 303 callers of height-one forms.
It is the concrete recommendation to check ("charge 2^16*B+1"). A replay from landed Lean text is a coordinator decision (replays are not the default). I flag it without a backlog item (see section 4).

**6. Minor / already ours.** SHA256SUMS plus manifest.json per package (we have). `prov.py` receipts (we have). `est.py` / `ds.c` random-path sampler for E[2^depth] leaf-count estimates (S to M; useful to size runs before launching; we do not appear to have an estimator in `affine`). `bprime_all.py` (covered by `pools.generate`). Shard-claiming recipe in `README.md` is a coordination procedure, not code.

## 4. Backlog items added
Top 3 (prio 2): the sieved off-leaf tiling mode (1), the negative-control and foreign-export verifier (2), the open-node census (3). Item 5 (HO) is left for the coordinator to route, since it is a decision about replays.

## 5. Caveats
All numbers above are the author's claims from their READMEs (Computed, unchecked by me). I did not open the data or Lean files beyond sizes. Their claim that nothing is Lean-checked for the sieve and hull and for the census holds as stated by them. I did not check whether item 5's claims are already in our notes (a `./p lit local` search for "2^16" in work memos found nothing quick). The repo is changing: pushedAt is 13 Dec 16:22 UTC.
