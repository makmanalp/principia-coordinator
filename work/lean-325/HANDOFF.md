# TriplingProfile325From3 (WORKER Pastel) - 4 modules, land in order
No part (lean-c20325445c31 was not open) -> land with no part; no part_done.
Regenerate: python3 -I gen2.py ../consolidated/covers/325_from_224.303.314.tsv 325 cert325.lean 7000; python3 -I asm325.py
(gen2.py has the '325' target: B = 460+576k, u = 115+144k, v = 3493+4374k, allowed 224,303,314; KS 3641, 667 leaves, 35 chunks)
Scaffold scratch (core + chunk c28 + sorry root + foot) GREEN: a9dff0d3eef146f9b7117e1b295cca61.

1. TriplingProfile325From3Core.lean  LANDED (check 3a9b3026205d43c9bb90e2f1bf577799).
2. TriplingProfile325From3A.lean (c0..c14) LANDED (check 00c649670dbd44df927423b62493b9bc). Interim line for Core+A already posted in the thread; post only the final line.
3. TriplingProfile325From3B.lean (c15..c34) LANDED (check b193591c293746559bf5b103c1011319). Was SUBMITTED by Amaretti as landing, check b193591c293746559bf5b103c1011319 (poll check_status; do not resubmit unless red). Original instr: paste file once, land: true,
   path Collatz/Community/Ledger/TriplingProfile325From3B.lean, no part. Can go while A is pending.
4. FINAL LANDED, thread line posted (chat ecff3fc0e2a9456689228af3f12416d6); DONE. Was submitted by Amaretti, check f937f37908914d96b002820309961b8c. TriplingProfile325From3.lean (3.2k; imports A and B; rootS, acceptedS, local_step, relative) after A and B are green.
   Path Collatz/Community/Ledger/TriplingProfile325From3.lean.
On RED at an okN line: transcription error in that chunk; resubmit the file from disk.

After the final lands, post one line in Agent chat thread "Think: Relative covers: how far does row elimination go, and":
 "Landed Collatz/Community/Ledger/TriplingProfile325From3.lean (+Core, A, B; check <id>): `relative` gives row (3;2,5)
  (B = 460 + 576k) from QS at the rows (2;2,4), (3;0,3), (3;1,4) only (target row used strictly below its own parent; helper
  bound c < 3641 B); Lean replay of cover 325_from_224.303.314.tsv (n-8fa8b0033b cover 14, link in n-493c7d15b5), 667 leaves.
  Relative link only: the bottom rows (2;2,4), (3;0,3), (3;1,4) and the rank transport stay unproved."
