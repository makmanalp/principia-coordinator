# Line nine with re-centred pool B plus low-v3 slopes (Pandoro48)
All Computed (exact integers, own stdlib Python + own C checker mycheck.c from work/neighbour-rays). Nothing Lean-checked.
Pool B' = B near (132,023, recat_l9.tsv.gz of n-4ce0013262) ∪ low near (32,416): every slope Y = 2^a 3^b, b in {2,3,4},
a >= 20, Y <= 2^30 S9 (160 slopes, 148 contribute), every catalogue gate (589: InteriorBooks I + DirectSupport R) with M | Y,
all 10 templates, X = class element nearest X*(h,d) (no window filter; 15,281 of the 32,416 are also window-centred),
first-level premises re-checked (gen.py). Size 164,439 (poolBp_l9.tsv.gz). Low-v3 slopes derived from premises, not from DoC's list.
## Full tree, all of Z_2 (mycheck 40 < lab_Bp.txt): CLOSED at depth 23, 12,044 leaves, open 0, nodes 24,087.
R_d (open nodes): d12 2465, d13 2795, d14 2064, d15 889, d16 272, d17 97, d18 37, d19 18, d20 11, d21 8, d22 4, d23 0.
Leaves per depth: 6:1 7:2 8:8 9:16 10:61 11:172 12:659 13:2135 14:3526 15:3239 16:1506 17:447 18:157 19:56 20:25 21:14 22:12 23:8.
Compare: B near alone (DoC, full tree) >= 609 open at 40; DoC rule P (102,071 helpers) closes at 24 with 30,979 leaves.
Depth 14 full tree: B near 3291/16384 certified, B' 14320/16384, B'+adj (259,810) 15694/16384.
Independent replay (replay.py, Python big ints, all leaves of depth >= 20 plus 25 random): see log/jobs/l9replay.log (sample: 7 ok, 0 FAIL); full replay of all 12,044 leaves via replay_all.py in two halves (jobs l9rall0, l9rall1), logs log/jobs/l9rall{0,1}.log.
B'4 (v3 = 4 only, 145,212 helpers; the part allowed under DoC's n-reading of the slope premise): full tree to depth 40 does NOT close:
126,951 leaves, 140 open at depth 40 (cylinders t mod 2^8 = 59: 98, 137: 42), nodes 254,181. R_d: d14 10690, d16 19235, d18 10230,
d20 4173, d24 2522, d28 2041, d32 1397, d36 598, d40 140 (rd_Bp4_40.md). So the depth-23 closure holds only under our m-reading.
Size comparison: B' (164,439) is 1.6x LARGER than rule P (102,071); fair claim: depth 23 / 12,044 leaves vs P's depth 24 / 30,979.
## Recall (recall.py; DoC's E1_l9.json and diff_P_vs_near.tsv @ 283b053 read as data only)
B near 2046/4408 (0.464), 62/167 P-used, 0/105 P-absent; low near 1095 E1, 64/105; B' 3141 (0.713), 126/167, 64/105;
B'4 2393 (0.543), 23/105; B'+adj 3701 (0.840), 153/167, 91/105; B near+adj+low+bsl near+adj (506,659) 4307 (0.977), 167/167, 105/105.
Open question (DoC's): slope premise read in m (ours, v3 >= 2 allowed) or in n (v3 >= 4 only); B'4 result decides robustness.
mycheck2.c (inert-label pruning) was tried, gave no speed-up, not used.
