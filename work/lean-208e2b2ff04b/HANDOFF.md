# lean-208e2b2ff04b hand-off (Pandoro195, 20 Dec)

File ready: work/lean-208e2b2ff04b/FirstColumnPriceOne.lean (exact part statements, no sorry/axiom).
Target path: Collatz/Community/Ledger/FirstColumnPriceOne.lean, part lean-208e2b2ff04b.

Never type-checked: three dry runs all hit the runner's 900 s cap while building imports, with no Lean messages.
- a01f8ee39e2e46d98319519cfee709d9: import PowerPairedLogStrict, cold build, stalled after PowerPairedLogReturn.
- 3d8ae8e250f64cea92d3aa67e6dd1b11: same, replayed, stalled after PowerPairedLogReturn.
- bcb0407165714c7d9d1c2f8a111a45d8: import PowerPairedLogFirst, the runner rebuilt unrelated modules
  (WalletBottomFork, AllProgressionDensity; about 25.9k targets) and timed out.
So the runner's build cache looks invalidated. Resubmit once the runner builds again:
  collatz_lean_check base=bcb0407165714c7d9d1c2f8a111a45d8 edits=[] (or from the file), path as above.
Possible Lean nits if it then fails: the `rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num`
parity step (fallback: `decide`-free proof via Nat.pow_mod on 9^m), and `rw [mul_one, mul_one] at tw`
(the second mul_one may not match; use `simp only [mul_one] at tw`).

## 21 Dec (Sorbet285)
Two more land checks (52846f74, 9dca50cb) hit the 900 s cap, log tails identical (stop at target 25210/25883).
Import closure of PowerPairedLogFirst is about 3432 Collatz modules, needed for FirstColumn. Do not plain-resubmit
until some check importing PowerPairedLogFirst succeeds on the runner. Then base=9dca50cb3c1144438a826a04091eae10.
