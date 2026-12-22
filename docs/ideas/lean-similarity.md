# Lean similarity: finding shared subsets of proofs (user idea, 20 Dec)

Compare two Lean blobs at the Lean level (not terms-as-text) to find related subsets of different proofs.

Levels, cheapest first:
1. Dependency sets/graphs: constants each decl references; containment and Jaccard; shared cores; clusters.
   Source-level approximation now (cached ledger, `./p lean decls/show`); exact via `Expr.getUsedConstants` needs a
   Lean environment (only Principia's build server; ask whether an #eval-only check file is allowed).
   Output: `uses` links in the knowledge graph.
2. Statement containment: A is a special case of B iff B's binders instantiate to A (isDefEq with metavariables;
   Loogle / exact? / DiscrTree). Needs Lean.
3. Anti-unification (least general generalization) of two statement or proof trees: the shared shape with holes.
   Works on Expr; roughly on normalized source.
4. Embeddings (LeanDojo/ReProver premise retrieval): fuzzy relatedness, not containment.

First use: Hart's criterion (AffineCriterion*, AffinePowerSaving) vs Q1'/12-21 charts (ResidueRigidity1221,
GreedyEdgeChartsQ1Prime): overlap at lemma level, for anton's steer of 20 Dec (can Q1' supply the extra condition?).

## Step 2: exact dependencies (21 Dec, local Lean v4.36.0 + Mathlib)

`./p lean exact build <stems>` (principia/leanexact.py): scans each file and its import closure (skips anything that can
run code at elaboration time, new syntax, or imports outside Mathlib/Collatz/Challenge, and whatever imports a skipped
file), copies only .lean text into ~/lean/collatz-local/ledger/src, compiles one module at a time with `lean` under
`sandbox-exec` (no network, writes only to ledger/build; `lean exact sandbox-test` proves it with a control run), then
runs our own extractor (`getUsedConstants` of type and value; internal aux constants inlined). Cache:
log/lean_cache/deps-exact.json. Query with `lean deps --exact`; `lean deps --vs-text` scores the source-level graph.

First run (Hart transfer/equidist closure + Q1' charts, 21 modules, 928 declarations, peak ~6 GB): Hart vs Q1' share
0 ledger declarations (exact; text said the same). Text edges on these files: precision 0.91, recall 0.86.
AffineCriterion/AffinePowerSaving are skipped: their closure imports Erdos1135.* (MazurPredecessorDensity).

## Step 3: the whole ledger from anton's snapshot (21 Dec, #470 + #411 scale-up)

`lean exact` is now incremental and mergeable: a module is rebuilt when its source text changed (sha256 next to the
olean) or any olean it imports, transitively, is newer; each build merges into deps-exact.json (per-module built_at,
source hash, snapshot commit; only the modules it re-extracted lose their old nodes). `--from-snapshot` reads anton's
snapshot clone (~/lean/snapshots/collatz-lean-ledger-snapshot) as text only: no lake, no git command, symlinks refused.
`--jobs N` compiles independent modules at once; it refuses when N x peak footprint exceeds free RAM or N x peak
resident size exceeds `--mem-gb` (what `./p jobs` caps: one lean is ~5.5-8.7 GB resident, mostly shared Mathlib pages,
but only ~0.7-3.9 GB footprint).

Scan of snapshot d8d5469 (25,177 ledger modules, 90 s, nothing compiled): 8,984 pass, 16,194 skipped. 15,484 of the
skips are only transitive. Root causes: 27 Erdos1135 files `import Lean.Elab.Tactic.Omega` (allowing that one import would
lift passes to 15,208); then `notation` (557 files), `init` (110, used as a plain identifier: a false skip), `#s`-style
Finset-card notation read as a `#` command (a false skip).

Sample (`build --from-snapshot --sample 40 --seed 1`; closures make it 473 modules): all compiled, 0 failed; 425
compiles took 5,526 compile-seconds (median 3 s, p90 21 s; tail: ThreeRiseCertificate 1,136 s at 14.3 GB resident,
19.4 GB footprint); extraction 80 s; cache now 498 modules, 27,295 declarations, 14 MB. A first try at --jobs 3 under
`./p jobs --mem-gb 20` was killed at 20.8 GB summed RSS; the finished run used --jobs 2 (2,742 s wall, ~92% busy).
Estimate for the 8,984 passing modules: ~13 s each, ~32 CPU-hours: ~11-13 h at --jobs 3 (it needs a --mem-gb of ~45,
or no cap, because of 14 GB outliers), ~17 h at --jobs 2; disk ~4.1 GB of oleans, ~0.4 GB of copied sources, a
~250 MB JSON cache (time to think about SQLite there). Allowing `import Lean.Elab.Tactic.Omega` would make it ~15,200
modules, ~55 CPU-hours.

22 Dec: the scan also allows exactly `import Lean.Elab.Tactic.Omega` (user approved), no longer skips `init` as a plain
identifier (refused inside attribute brackets only) or mid-line `#s` card notation, and refuses `by_elab`, simprocs,
tactic extensions, raw and interpolated strings. `--timeout SECS` (default 900) kills a slow compile and skips its users
(`dep timeout`); `./p lean exact --slow [--top N]` lists the costliest modules from the cache.
