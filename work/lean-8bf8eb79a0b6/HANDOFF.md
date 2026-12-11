# HANDOFF lean-8bf8eb79a0b6 (Panforte11 -> fresh fixer)

Draft: work/lean-8bf8eb79a0b6/ExactGateMeetWord314.lean (complete, ~21 KB, sorry-free; edit this copy only).
Target landing path: Collatz/Community/Ledger/ExactGateMeetWord314.lean, part lean-8bf8eb79a0b6.

Pending scratch check: 7bf378bbbfc0411ab949beb1e76258a4. It was still QUEUED at handoff, so there are no errors yet.
  Wait: ./p wait --check 7bf378bbbfc0411ab949beb1e76258a4 --wake 270 --part lean-8bf8eb79a0b6 --thread "Lean: Row 314: the cylinder B = -D314 mod 2^55 is paid by an"
  (A background wait from Panforte11 may still be running; it is harmless.)

What the file contains:
- price224/price303/price314: exact W at low Bottom heights (generalizes the private price303/314 in ExactGateLowCylinders).
- A generic positive-offset engine: Form (2^i*3^c*z+e), Move F k/E/O/N/U, siteK (certified exact site coefficient from e%3456
  and the 2-adic height bound), siteOK, execWord, execWord_sound, and `meet` (two arms reach the same form => P B <-> P (9B-1)).
- cyl z = 2^55*9*z + 124906673013060178, wordB (119 moves) and word9 (70 moves), runB/run9 by decide +kernel
  (both end at <22,13,2575903479508>). `pay`. `decompose`, `RemainingWithout55`, `criterion_without_55`.
- Python mirror: engine.py (run as in the session; all 8 sites accepted, ends equal).

Likely fragile spots if it fails:
- siteK_sound split_ifs branch order (expects 303, 224, 314, then absurd); site_pos `simp [he]`.
- `ite_eq_right` patterns copied from ExactGateLowCylinders.price303/314.
- conv_lhs rewrites `show f.c = (f.c-4)+4` in the N/U cases; omega in decompose (big literals).
- Kernel decide time for runB/run9 (should be small).
- LANDING-only traps: no docstring before set_option; the only foreign unfolds are ThreeExtendedSkipRank.W and
  ThreeLow224RankWindow.W/W (already unfolded in imported EvenCoverActualParent, so the eq lemmas exist). D314 is accessed via rfl.

On green: land with land:true and the same source, then part_done with these points:
Lean names ExactGateMeetWord314.pay, criterion_without_55, the meet engine and price224/303/314. The row-314 cylinder shrinks
from depth 440 to 55. Connection to Collatz: pay removes the class 2^55 | 82+288h+D314 from the row-314 clause of
ExactEvenGateCriterion.Remaining; criterion_without_55 gives residue agreement <-> RemainingWithout55, which feeds
ReachesOne -> noDivergentOrbit/noNontrivialCycle. The rest of the three Remaining clauses stays open.
Possible follow-up: the 16-site depth-53 word (cert_314_53.txt) with the same engine (only the word list and r0 change),
and row 303 depth 39 (Amaretto13) can import this engine.
