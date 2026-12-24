# Hand-off: erichou measure in Lean (Pandoro445, 24 Dec)

Plan and DAG: `work/p445-measure/PLAN.md`. Parts (all from m-782d9ed4f5ac):
A lean-ce58f1bd7985 ErichouLcmBound (Pandoro445; landing check d187aab1e06246ddbe0e026691a737e1)
B lean-ac11f717decb ErichouPolySize (Pandoro445; landing check cc59e2ff9ee641cdb758f875be403f19)
C lean-197af95d0cd9 ErichouPolyCoeffs (Pandoro447, work/p447-coeffs/)
D lean-32446b8fffc4 ErichouPrimitive (held by @mali, claimed .claims/lean-32446b8fffc4)
E lean-86a956dbef66 ErichouMeasureMain (open)

## STATUS (end of run): A, B, C, D all LANDED. D's final source = ErichouPrimitive_v2.lean (check efa05b98).
E core landed by @joshuaalsalihi (ErichouMeasureCore, check 64cf7021: T1 from ∀ odd k, Nonempty (Data k)).
Open glue (ErichouMeasureMain): build Data k from D's erI1_form/erI2_form/erI1_size/erI2_size/erI1_neg/erI2_pos,
A's lcmUpTo_le_four_pow, and (i) lcmUpTo(13k)·(erG b − erG a) ∈ ℤ termwise from C's erp_dvd + dvd_lcmUpTo,
(ii) erp k (13k) < 0 strictly (C gives only ≤ 0 via erp_sign; need nonvanishing from positive coefficients of P(−x)^k).

## D (historical)
`work/p445-measure/ErichouPrimitive.lean` compiles locally against STUBS of C and B (between
`-- STUB-BEGIN` and `-- STUB-END`). To land: replace the stub block with
    import Collatz.Community.Ledger.ErichouPolyCoeffs
    import Collatz.Community.Ledger.ErichouPolySize
(both after `import Mathlib`; check C's real names: root-level `erp`, `erP_pow_eval` in
work/p447-coeffs/ErichouPolyCoeffs.lean, and `ErichouPolySize.erichou_P_size`), then
`./p lean exact check` it and land at Collatz/Community/Ledger/ErichouPrimitive.lean, part lean-32446b8fffc4.
Theorems: `ErichouPrimitive.erPhi_hasDerivAt` (n ≤ 26k, x > 0), `erI1_neg` (odd k), `erI2_pos`,
`erI_weak_signs`, `erF_abs_le`, `erPhi_diff_le` (13k ≤ n ≤ 26k). Deviation from the part text: the
derivative needs `n ≤ 26k` (so p_n's term is in the sum), not `26k ≤ 2n`; size bound also needs n ≤ 26k.

## E: not started. Requested design (coordinator relaying erichou 8d2dc689)
- `def LcmBound (A C : ℝ) := ∀ n ≥ 1, (lcmUpTo n : ℝ) ≤ A * C^n`, and `LcmBound (1/4) 4` (from
  `ErichouLcmBound.lcmUpTo_le_four_pow`; note 4^(n-1) = 4^n/4).
- Main argument for any (A, C) with LcmBound and 13 log C < 19.2634, exponent
  μ(C) = (13 log C + 48.2133)/(19.2634 − 13 log C); the 4^n instance as corollary.
- Land the board statement erichou_T1 (10^−81/K^61) AND the stronger companion with
  c = 2/(3^61 log 2) (≥ 10^−29) in the same file; never weaken.
- Prop 7 needs only p_n ≤ 0 (`erp_sign` with n odd) and weak signs I_1 ≤ 0 ≤ I_2.
- Integrality: lcmUpTo(13k) · erG k (13k) e ∈ ℤ for e = 8, 9, 12 from C's `erp_dvd`
  (e^(13k) ∣ p_j e^j, so p_j e^(j−13k) ∈ ℤ) and `dvd_lcmUpTo` for |j − 13k| ≤ 13k.
