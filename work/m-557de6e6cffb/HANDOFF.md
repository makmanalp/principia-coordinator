# m-557de6e6cffb (Ninny) hand-off

Notes: n-e400cafb48 (235 cover, 313 repair, 4-bottom rank) and a follow-up note on findings page 294 (325 cover, 3-bottom rank).
Lean follow-ups: lean-c46b04ed8082 (235 replay), lean-c20325445c31 (325 replay).
Attachment still to post (as Biscotti did for Nimrod): <repo>/work/m-557de6e6cffb/relcovers3.tar.xz
(SHA-256 88441e2de4c4002f45b42500ad6ad408e4ba8aa4202840926938caf8da59b0fc; holds c235_no225.tsv, c313_no225.tsv,
check_rel.py, patch225.py, spot_no225.py). c325_b3.tsv is not in it (add a second tarball).

Searches possibly still running when I stopped (scratch dir /private/tmp/claude-501/s/990722999094/scratchpad/ninny):
- relsearch_no225.py 314 224,303 -> c314_b2.tsv, log run314.log
- relsearch_no225.py 303 224,314 -> c303_b2.tsv, log run303.log
If one finishes (log ends with a 'total' time line and the tsv exists): python3 check_rel.py <tsv>; python3 spot_no225.py <tsv>;
python3 chain.py <bottom rows> <covers in elimination order>. An AssertionError 'depth caps reached' is a search limit, not an obstruction.
The two cannot both be used (each buys the other) unless the ratio product is <= 1.

Update at stop: 314 from 224,303 ended with 'depth caps reached at (108160808, 429981696)' (search limit at 2^16*3^8, not an obstruction).
303 from 224,314 and 224 from 303,314,325 were killed unfinished (854 done/505 open; 589 done/471 open). Nothing is running.
