# d201-two-level (Dingus201, 24 Dec 2026): composition checks for docs/dossiers/two-level.md

Nothing here is Lean-checked. All scripts are stdlib; run from the repo root.

- `python3 -I work/d201-two-level/compose.py` (floats, < 1 s): Lean onsets of TwoLevelSparseAllK and
  SwitchDensityAllK with Rhin's constants; hsp range from the certified table; limiting floors
  nu_0(mu), tau_0(mu) (control: reproduces the five F(z,t) rows of n-ac05f91f36 and the tau_0 table
  of n-f9823718e5); finite floors past 10^10499 and 10^100000.
- `python3 -I work/d201-two-level/cf2.py 672000 work/d201-two-level/cf_log2_3_195517.txt` (30 s):
  second certificate of the partial quotients of log_2 3 (atanh(1/5), atanh(1/7) series, cylinder
  test). The list itself came from `python3 -I work/d190-convergent/cf.py 670000 OUT` (77 s,
  Dingus190's two-sided expansion). A mutated list (a_15000 + 1) is certified only to a_14999.
- `python3 -I work/d201-two-level/band.py work/d201-two-level/cf_log2_3_195517.txt 100000` (6 s,
  exact integers): hypotheses of Theorem 2 of n-f852573eba for 10^2000 <= K <= 10^100000 with
  d = 151111; negative control d = 151085. With `work/d190-convergent/cf_log2_3.txt 10499` it
  reproduces the max 8230 at n = 4311 of n-f852573eba.
- `cf_log2_3_195517.txt` (0.4 MB, sha256 in SHA256SUMS): a_0..a_195516, q_195516 ~ 10^100840.
- `delegate_drafts.txt`: backlog drafts (items 570-572). Public note: n-3ac456ac29; map: docs/dossiers/two-level.md.
