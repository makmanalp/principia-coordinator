# Predictor harness (Pandoro204, 20 Dec 2026)

Shared checker for anton's Hart–Leen predictor steer (#general 4f88f227). Given a Boolean rule g and a column
pair (k; r, s), it reports per world 3x+d and label f:

- the Hart normalization of the pair: `AffineForm.norm` (AffineCriterionBase) with T_d, computed both
  literally (`core.lean_norm`) and via anton's `binary_column_normalization` (AffineBinaryColumns.lean:
  norm(2^k n + r) = (3^t, T^k r)); the two are asserted equal. For d = 1 this is the Lean object; for d ≠ 1 it
  is the d-analogue (not a Lean object);
- errors |{x in [2^j, 2^(j+1)) : g(x) ≠ f(x)}| per octave, unresolved x always counted as errors, and a
  least-squares slope alpha of log2(errors) over the last 8 octaves (errors ≈ X^alpha);
- orientation violations g(2^k n + r) = 1, g(2^k n + s) = 0 per n-octave (printed on the x-octave row j,
  n-octave j − k), with the minimal failing n and overall min/max failing n; the true rows f(1,0), f(0,1);
  row errors (n with an error at 2^k n + r or 2^k n + s; for an oriented g, row err ≥ f(1,0));
- Dingus149's survivor test (n-15ddb06585): s_j = share of classes n mod 2^j whose depth-(k+j) forms have not
  merged, computed per n from merge depths (equal T^i value and equal odd count at some i ≥ k) and checked
  against pairchain.surv_rel in the tests; f-bad/surv = (b10 + b01)/s_j, f-bad off surv (must be 0), and the
  same disagreement for g.

Every number is finite evidence below X: **EMPIRICAL ONLY**. Zero errors for g = 1 on 3x+1 prove nothing
(anton's note); an alpha < 1 is not a proved power saving.

## CLI

    python3 -I work/predictor-harness/harness.py --rule <file> --pair r,s --k K --X 2^N \
        --worlds 1,-1,5 [--avoid5] [--labels reach1,five,basin5] [--enforce] [--param key=value] \
        [--reference] [--json out.json]

- `--worlds`: odd d ≥ 1 or d = −1 (d = 7 is a fine generic world).
- `--labels`: `reach1` (basin of the cycle that 1 enters; for d = 1, −1, 5 that is the cycle through 1),
  `basin<m>` (basin of the cycle with minimum m, e.g. basin5, basin17 in 3x−1), `five` ([5 | x]),
  `avoid5` (orbit never visits 5). `--avoid5` adds the control (3x+1, avoid5).
- `--enforce`: orient g by construction, g(2^k n + s) := g(2^k n + s) or g(2^k n + r) for n ≥ 1, so the
  violations are 0 and the error columns show the price (anton's "first experiment").
- `--reference`: the stdlib engine (core.py) instead of the C helper; use only for small X.
- Output: a compact table per (world, label) on stdout and JSON (default `results/<rule>_k<K>_<r>_<s>_X<N>.json`).

## Rule interface

A rule is a Python file **you wrote** (project rule: others' code is data; transcribe their rule into your own
module). It defines `NAME` and one of

    def g(x: int, ctx) -> int          # pointwise, called for 0 <= x < ctx.N
    def table(ctx) -> bytes | bytearray # whole table of length ctx.N (recurrences, automata, sieves)

Nonzero means 1. `ctx` has `d`, `label`, `k`, `r`, `s`, `N`, `params` (from `--param`), `T(x)` (one step of
T_d) and `oracle()` (the 0/1 label table; calling it marks the run ORACLE in the output). Examples in `rules/`:
`one.py` (g = 1), `oracle_f.py` (g = f), `planted.py` (f flipped on squares: exactly floor(sqrt(X−1)) errors,
alpha ≈ 1/2), `descent.py` (sign-blind 2-adic formal-descent rule, fails in 3x−1), `four_tap.py` (erichou's
moving four-tap recurrence p(t+16m) = c + p(t) + p(t+1) + p(t+8m), n-06a325f652).

## Engine and cache

- `core.py`: stdlib reference (labels with cycle detection, norms, merge depths). `fast.c`: the same
  algorithms in C (compiled on first use into the cache dir); `test_harness.py` asserts reference == fast.
- Label byte per x: bits 0–5 terminal-cycle id (discovery order), bit 6 visits 5, 0xFF unresolved
  (10^4 steps then Brent cycle search up to 10^6, or 64-bit overflow).
- Cache: `$PH_CACHE` (default `$TMPDIR/predictor-harness-cache`), one byte file per world, read by prefix;
  cap 1 GiB in all, X ≤ 2^27. Memory ≈ 4–6 × X bytes per run.
- Tests: `uv run pytest -q work/predictor-harness/test_harness.py`.
