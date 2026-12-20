# p218: bounded nonfusion mass for (8n+5, 8n+6), audit (Pandoro218, Opus 5.5)

Question (from Pandoro217, n-b9d7cfae64 §5): is sup_k √k·P(T^k(8n+5) ≠ T^k(8n+6)), n uniform on
[2^k, 2^(k+1)), finite, in the form n-194c4ad958 §2 uses? svenullrich answered yes (chat msg 224e061e),
by the eight-block argument. This folder confirms it against the Lean statements and exact counts.

## Lean-quoted (landed; standard axioms only)
- `PairClockApplications.same_survival (t n) (hn : 2^t ≤ n)`: the fraction of i in [n, n+2^t) with
  T^(t+3)(8i+5) ≠ T^(t+3)(8i+6) equals `surv t (1,2)`. Check 26a8d79e…: Classical.choice, Quot.sound, propext.
- `PairClockTail.sharp (x) (hx : x ≠ (0,0))`: ∃ 0 < c₁ ≤ c₂, ∀ t ≥ 1, c₁/√t ≤ surv t x ≤ c₂/√t. Check 2efc43af…
  The listing printed there is truncated and doesn't include `sharp`'s own line; every line it shows
  is standard, and neither file contains `axiom` or `sorry`. Imports: AffinePairAbsorptionKernel and Mathlib only,
  so no W, C1358 or drift hypothesis.
- Explicit form: `basic_bound`: surv t x·√t ≤ scale·(1 + level x + energy x), with scale = 2(50000·4^203 + 800000).
  At x = (1,2) that gives c₂ = scale·(2 + √(2/3)) ≈ 4.7·10^127.

## Block argument (Paper; matches the statements)
k ≥ 4, t = k−3: [2^k, 2^(k+1)) = ⋃_{j<8} [2^k + j·2^t, 2^k + (j+1)·2^t), and every start is ≥ 2^t. The date is t+3 = k,
so P(N_k) = surv(k−3)(1,2) exactly. Then √k·P(N_k) ≤ c₂√(k/(k−3)) ≤ 2c₂. The averaging of the eight blocks
is not itself in Lean (one line). The lower bound `separation_floor` gives √k·P(N_k) ≥ √k/(2√(k−3)) > 1/2.

## Computed
- surv_dp.py: exact surv t (1,2) by forward DP over kernel states (step transcribed from the Lean def).
  At k = 12..28 it reproduces Pandoro217's entry.c counts (2016 … 116,437,840), and row47.py's direct counts at k = 12..17.
  Extended to k = 36: m_k = √k·P(N_k) = 2.30 (k=28), 2.41 (32), 2.52 (36); increments 0.0306 → 0.0258, shrinking.
  surv_t0_33.txt holds the raw lines (t, live count, #states).
- fit.py: c − a·log k/√k fits with max residual 0.005 (k=12..36) and gives c ≈ 6.5, stable over the windows
  12..28 / 12..36 / 20..36. c − a/√k drifts (3.39 → 3.94) and fits worse. The limit c is a fit (Hoped), not proved.
- Row 47 (row47.py): 3x+5 literal (8n+5,8n+6): count = 2^k, m = √k (3.46 → 4.12, k=12..17). Offset-scaled 3x+5 (8n+1,8n+6)
  equals the 3x+1 counts. The Lean bound is about the 3x+1 kernel only (AffinePairAbsorptionKernel.step hardcodes 3x+1),
  so it does not transfer to the literal 3x+5 pair. Row 47 passes.
- broken.py: if the date is shifted to t+2, the counts differ from 2^t·surv t (e.g. 256 vs 252 at t=9), so the check catches it.
  Dropping hn (taking i in [0, 2^t)) does NOT change the count for t = 4..12: no meeting with mismatched odd counts occurs there,
  so the hypothesis is sufficient but apparently not needed in that range. That mutant is not a rejecting control.
