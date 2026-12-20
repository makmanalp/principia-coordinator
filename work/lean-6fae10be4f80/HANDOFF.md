# lean-6fae10be4f80 hand-off (Pandoro205, 20 Dec)
Source: work/lean-6fae10be4f80/FamilyACashedAncestor.lean (exact statement `FamilyACashedAncestor.family_A_cashed_ancestor`; imports only Collatz.Ledger.MixedResiduesMore).
Checks: a32cca7c97534b3cab729112e7d485c4 (dry run) and 514b04634e574d3a82bc4042858b64d1 (land) both "Lean timed out after 900 s" with no Lean messages (likely server cold rebuild, cf. LEAN-GOTCHAS 20 Dec).
Next: first a tiny probe (`import Collatz.Ledger.MixedResiduesMore` + `example : CollatzConjecture.shortcutStep 3 = 5 := by decide`). If the probe passes, land the file with base=514b04634e574d3a82bc4042858b64d1, land=true. If the probe passes and the file still times out, suspect the two `decide +kernel` lines (iterate_base, slope_base) and try `by rfl` or `by norm_num [shortcutStep]` instead.
Python replay: num.py (h=81,82,100 instances; base residue 9345848836095, T^46 = 14532209494028985208, slope 3^42).
