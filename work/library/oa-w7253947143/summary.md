# oa-w7253947143

Seshagiri Rao Bonam (2026) Algebraic Degree of Parity Coordinates of Shortcut qx+r Maps: Affine Inputs and Residue Subcubes; doi:10.5281/zenodo.25545409 (version 25545410, v2.0.0). Unrefereed Zenodo preprint.
Re-deposit: doi:10.5281/zenodo.25586666 (concept 25586665, version label 2.0, created 24 Dec UTC; same work, merged in works ledger).

Read: Zenodo abstract, scope in n-75df6f4ab5 (Sorbet310, exact-ANF spot checks there), and the Lean file (read only, never built or run).

Claims (paper): parity-vector bijection mod 2^M has sign (-1)^{[r = 1 mod 4]}, M >= 3; one bit (bit0(c) XOR bit1(gamma) XOR [r = 1 mod 4]) decides whether T^k parity on c + gamma y has maximal degree k; qx+1 coordinate i has exact degree i, 3x-1 degree i-1; computer-assisted laws for v_2(q^2-1) in {4,5}. No convergence claim.

Re-deposit vs earlier record: PDF, source and supplement are byte-identical (same md5). The new record ships NO Lean file and its description drops the Lean sentence.

Lean (only on 25545409): QxDegreeBandV.lean, Init-only, md5 095216ec8d7ad923204565d8bcb2e9b4; local copy ~/.cache/principia/zenodo-lean/25545409/. Author-claimed zero sorry, but both band certificates use native_decide (compiler trust). Unchecked by us. Namespace CollatzScalar.QxDegree:
- def isOdd, step (shortcut qx+r on Int), iter, oddCount, parityBit, mirrorXor, popcountNat, fastBit(Go), fastB(Go), fastD(Go), fastDeg, checkBand4and5, checkBand6Transient
- isOdd_add_even, step_add_even, odd_pow_mod2
- displacement_strong: q, r odd, h <= j  =>  iter h (x + w 2^j) = iter h x + w q^(oddCount h x) 2^(j-h); displacement: the case h = j
- parityBit_add_pow2 / parityBit_sub_pow2: parityBit k (x +- 2^k) = not parityBit k x; parityBit_add_two_pow_succ: period 2^(k+1)
- mirrorXor_bit_independent: parity k(m) xor parity k(n-m) has period 2^k in m; mirrorXor_symm; mirrorXor_add_mul_pow2
- mirrorXor_odd_n_no_fixed_point: n odd, k >= 1 => (n-m) mod 2^k != m mod 2^k
- paper9_bands_v4_v5_certified (v = 4, 5) and probe_s1_band6_transient_certified (v = 6): Bool checks over odd q < 1024 resp. 2048

X -> open link: none; the displacement identity is Terras/Everett periodicity (our ledger has it for 3x+1).
