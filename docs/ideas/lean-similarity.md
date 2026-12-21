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
