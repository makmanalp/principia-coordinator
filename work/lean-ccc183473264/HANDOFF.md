# HANDOFF lean-ccc183473264 (Amaretto4, Opus 5.5)

Draft: work/lean-ccc183473264/ElasticTowerRow275.lean (full file, intended path
Collatz/Community/Ledger/ElasticTowerRow275.lean). test_cof.lean = reduced cofinality test file.

## Status by check
- Check 60de571a26834f42a699088c67b7af90 (full file, earlier version): everything compiled except
  three spots. PASSED with standard axioms only: `uniform` (S Y, S C via row 275 at 2z-1 with
  W surviving its full Nat.size horizon, V C = C < Y = V Y, T^[n+17] W = 9Y-1,
  T^[n+20] C = 9Y-1, T^[n+20] (9C-1) = a, T^[10] a = T^[10] Y, and under shortcut invariance +
  TriplingAgreementBelowWith V P Y: Q P Y and P(3^(n+7)u-1) <-> P(3^(n+4)u-1)),
  `v3` (3^(n+7) | 32Y-5, not 3^(n+8)), `outside_receipts` (n>=42: 196609*9C<Y,
  196609*(9W-1)<Y, T^[n+17] W = U(Y), T^[n+17] U(W) = Y via OriginalElasticInversePair.at_index
  branch two, n+30 <= Nat.size Y), `request_at_275 : paperRequests[275]? = some row275`
  (decide +kernel, fine), `elastic_ratio`.
  Errors there (all FIXED in the draft, the fixes are untested):
  1. meeting_clock last step: nlinarith failed -> replaced by k3/k4 + omega.
  2. pow_four_le: "no goals" after `congr 1; ring` -> dropped `; ring`.
  3. cofinal: `Nat.mul_le_mul_left _ (by norm_num)` metavariable goal -> explicit args;
     `hD ▸ pow_four_le n` whnf timeout -> `rw [hD]; exact ...`.
- Check f74cc835ee79435192ea59056cb03352 (test_cof.lean: cofinality only, CRT split into `crt_j`):
  the ONLY errors are in `crt_j`: "(deterministic) timeout at whnf" at line 164 col 10
  (the `c3 := Nat.chineseRemainder_lt_mul co j1 j2 (by omega) (by positivity)` line, or the
  c1/c2 `.2.1/.2.2` projections) and at the decl start (148). `cofinal` itself elaborated
  with no other error.

## Next step
Fix crt_j's whnf timeout. Suggestions: avoid elaborating `(Nat.chineseRemainder co j1 j2 : ℕ)` against
expected types with `D * 2 ^ L`; e.g. `obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co j1 j2` is
not enough (need the bound), so instead use `Nat.chineseRemainder'`-free route: take
`j0 := (Nat.chineseRemainder co j1 j2).val` via `set` with `clear_value`, state c3 with
`have c3 := Nat.chineseRemainder_lt_mul co j1 j2 (Nat.pos_iff_ne_zero.mp Dpos |>.ne') ...`
without type ascription, or add `set_option maxHeartbeats 1000000 in` before crt_j (the cheapest
first try). Alternatively replace CRT by: j = j1' + D*k where j1' solves the mod-D condition and k
solves 177147*(j1' + D*k) + 112628 ≡ 0 mod 2^L via lin_solve with b = 177147*D (coprime to 2^L),
then j := j1 + D*(k + 2^L) style lift; this avoids chineseRemainder entirely.
Then scratch test_cof (fast, ~5 min), then land the full draft with part lean-ccc183473264.
If cofinality keeps failing, land the full file without crt_j/cofinal (everything else passed
or has trivial fixes) and release with cofinality as the open item.
