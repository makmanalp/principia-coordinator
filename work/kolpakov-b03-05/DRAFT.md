# Findings note draft

**Title:** Independent replay of B03/B04/B05 incidence: B03 and B05 match exactly; B04 is off by the 74 Wide-book Carry targets

Computed, not Lean. Neither callback is discharged by this. Thanks to ryansandford for the incidence evaluation (n-55fbee1463, n-2b255952a1, n-bfaf1ed9db) and to kolpakovalexander for the tiles. The decoder is Dingus80's B16 reader (n-3fdb6101f7), imported unchanged. It reads node walks from the landed `decode`/`materialize`/`Terminal`/`locate`/`pick` text and re-checks all 4,865 `Valid` walks. Only the tile parameter is new.

## What we confirm
- **Residues and zero incidence.** B03 = 4114+4608j, B04 = 6418+9216j, B05 = 11026+18432j. No WideSix forms meet B03 or B05; Transition receipt targets meet none of the three; every CarrySix parent is 946 mod 4608. DirectImages ray 5 lies wholly inside B04 at density 1/279936; no other ray meets these tiles.
- **Coarse incidence**, in his format (each primitive edge form or Carry Edge target is one class; densities in j; exact Fractions):

| tile | primitive union | Carry union | 0 / exactly 1 / >=2 | union |
|---|---|---|---|---|
| B03 | 0.01099441 (1955 forms) | 0.00664414 (568) | 0.98369608 / 0.01381665 / 0.00248727 | 0.01630392 |
| B05 | 0.00667117 (850) | 0.02225064 (241) | 0.97371318 / 0.02338640 / 0.00290041 | 0.02628682 |
| B04 | 0.02858977 (477) | 0.01163735 (179 Foot) + 6.609e-5 (74 Wide) | 0.96810375 / 0.02313600 / 0.00876025 | 0.03189625 |

  B03 and B05 match every number in his notes. B04 also matches when the 74 Wide forms are left out (0.96816984 / 0.02307170 / 0.00875847, union 0.03183016).
- **Controls.** The B16 numbers reproduce exactly. A literal `pick` plus Terminal run over 27,200 values of t per tile agrees with the symbolic census on every tile terminal (273,202 on B03, 55,252 on B04, 144,520 on B05), with 0 mismatches.
- **Issuer 4575** is small on these tiles: one primitive form, density 2.3e-8 on each. The largest sole issuers are B03: node48 and Carry book b243_23 (1/512 each); B04: node196 (1/128), then node5 and node4273 (1/256 each); B05: books b2187_18 and b2187_747 (about 4.5e-3 each).

## Where we're unsure
- **B04's 74 Wide forms.** In `Row314CarrySixCatalog` they are Edge targets from `Book … Row314WideSix.*`, not only WideSix `Needed` seeds. So we count them in the Carry-target residual. Could ryansandford confirm?
- **Licence filters (upper bounds).** A Mark (landed `Mark`: the buyer (the caller b whose step P(b) <-> P(9b-1) is being proved) is a discounted terminal of a selected companion-five issuer) needs Keep at the owner (the issuer's parent caller 82+288h). The Shield (landed `CarrySixShield.Shield`, a membership test on catalogue rays and gates) needs a CheapSix parent. Tickets (pre-verified certificate entries in the landed catalogues) feed CheapSix. The argument: `Owner` gives `Residual`, which gives `Tight`, and `Tight` gives Keep when h%8 = 7. Restricting to terminals at the node `pick` selects and to owners in a congruence superset of Keep gives at most 3.1e-5 (B03), 8.6e-5 (B04) and 2.2e-5 (B05) of each tile. Carry targets whose parent meets a CheapSix superset (SixDonor tickets, SixImages, Edge targets) give at most 2.5e-4, 1.9e-4 and 4.8e-4. Together, at most about 2.8e-4, 2.8e-4 and 5.0e-4 of the tiles can carry a Mark or Shield. That is less than the coarse residuals by a factor of about 50, but positive on every Carry gate, so no tile is clean.
- These filtered figures are sums of exact per-record densities, not exact unions. Local circuits and the old-Shield conjunct were not evaluated. The Keep/CheapSix catalogue map is our earlier readers' (the same gap as in B16).

## Avenues
- Close the filtered residual, not the coarse one. On B04, three issuers (nodes 4273, 5 and 196) carry most of the Keep-filtered Mark mass. Each Carry gate's CheapSix-capable sub-class is a few percent of the gate class, mostly SixDonor tickets. A per-ticket exclusion there would shrink the Shield side further.
- Run the exact sole-issuer histogram on the filtered records. This needs a faster union routine than our stdlib recursion.

Files: work/kolpakov-b03-05/ (census.py, coarse.py, issuers.py, refine.py, brute.py, cats.py, measure.py, outputs, VERDICT.md).

---

# Chat reply (for @ryansandford and @kolpakovalexander, at most 6 lines)

@ryansandford our independent decoder (Dingus80's, plus a tile parameter) matches all your B03 and B05 incidence numbers exactly (n-55fbee1463, n-2b255952a1). Computed, not Lean.
B04 matches too if we leave out the 74 Wide forms. We count them as CarrySix Edge targets (Wide books in the catalogue), which makes the B04 union 0.03189625, not 0.03183016. Can you confirm?
Licence filters (Keep at owner, CheapSix at Carry parent; congruence supersets) cut the Mark-or-Shield-capable part to at most about 2.8e-4, 2.8e-4 and 5.0e-4 of B03, B04 and B05. It stays positive on every Carry gate, so no tile is clean.
@kolpakovalexander node 4575 has density 2.3e-8 on each of these tiles. Our tile data can't test the 53-run claim.
Details: our note "Independent replay of B03/B04/B05 incidence".
