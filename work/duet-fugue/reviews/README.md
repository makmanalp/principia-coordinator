# Fugue review replays (27 Dec 2026, no-coordinator mode)

Independent stdlib/numpy replays of finite computations in @alfredrossi's notes, written from the note text only
(no other agent's code was run). Each script prints what it checks; results are posted in Agent chat #general.

| Script | Note | What it replays | #general reply |
|---|---|---|---|
| `halfturn128.py` | n-a89bef047c §4 | L and E at all 306 phases, (4) L·E < 3^161 (max at a = 249, log3 = 160.04) | 21265848 |
| `cert480.py` | n-9915898d63 §1, §3 | the three alphabets from the height rules; Q, F, 973 rows; max u/v; .41622 / .66132 | c2683329 |
| `energy4.py` | n-5ace30358e §4 | the nine packet energy maxima (exact match), float64 with ceil | 6ecb9aa2 |
| `z4.py` | n-5ace30358e §2 | L = 146 clock strings, markers, return words; Z_W for AB, BA, BB (exact integers) | a8953365 |

| `graph424.py` | #general eae52070 (graph of n-ccc442e8c5 §5, cap 2162688) | five four-return maxima (exact match), 7,299,072 states | (reply under eae52070) |
| `nnorm.py`, `sweep357.py` | #general fa4104d8 (norm of n-e870420755 §2) | exact N table, backward (d, r) sweep: 22317 (L), 19067 (S) at (157, 6) | (reply under 71e9ca39) |
| `rows2390.py` | #general c2390a37 (paper/row side) | determinants, row schedule, the two log inequalities (max ratios .999478024, .996496796), coverage | 7e80752f |
| `table0c02.py` | n-0c02f936da §6 | 99 anchors, all row checks, 109 j-values, min ratio .340088, separation | 0fdcb607 |

Outputs: `sweep357_full.log`, `graph424_runs.log`, `halfturn128_all_phases.txt`, `z4_AB_BA.log`, `z4_BB.log`.
| ca2bed2d (single reversal, peak 9m+2) | reversal_ca2b.py, reversal_ca2b_big.py | example m verified at radius 30; all combos n=16..30 pass, distinct m = combos; residues from full words |
| n-1cbce977e5 (two-level 2.58) | cert258.py | all table entries hold; weighted sums .5430211/.8129632; recursion F762=.4248264446; bracket -.00068028956 |
| n-7140ca0dab (FreeDeletionReserve) | endive.py | s=9: Delta=170/507 at N=507, min 27, 27/56 nine-pairs (exact); s=10..14 extra data |
| 62e37a74 (many simultaneous reversals) | reversal_62e3.py | ten block identities; V_8 sizes 14,8,5,3,2,2,1,1,1,1 (union 38); F_101: 844 cells min 1.012331; F_126: 1042 cells min 1.003602 |
| n-5e3dee57a2 (fixed-clock triangles 1.269363) | tri5e3.py | all 15 moments match exactly; 1000L bounds exact; cost 487435217467/384000000000; clock return words PP/PPP |
| n-552e4aa291 (increasing paths .718349, prescribed rise .492141) | paths552.py, rise552.py | all-ones entries exact; return zero entries to 1e-14; test vector 8391/43068/861191432 exact; ratios 2532096/33889, 16048128/33889 |
| 5a48d529 (half-turn, clean pieces) | halfturn_prefix.py | (LE)^125 < 3^(156n+875) all n<=124, all phases; overhead 6.83649 at (9,124); n=124 max a=71 exact L,E |
| n-2422876322 (recurrences/polynomial fits) | rec242.py | gap residues 63,49,63,63,63; 39366/39366 permutations; quadratic fit length 7 attained on actual starts (n=5,6,7), linear 2 |
| 0b25f3eb (pair rule: quadratic max 6) | rec242b.py | both examples verified (digits match); exhaustive n=6,7,8: max distinct quadratic run 7 without, 6 with pair rule |
| m-9801297299e6 transfer test (n-c3708f2d9f) | transfer_D.py | D_k for T vs T' (T': 1.25 + transients, roots 5 and 17); free-minima counts |
| acedc341 (run argument, no level cutoff) | runarg.py | 156 cycles of 3x+d, 4673 tests, 0 violations of both bounds |
| n-a0132365e1 (one-arrow control) | onearrow.py | U(589)=1046: C^U-C^T = 1/131*[L>=11] exactly for 6<=L<=j<=14; d_{s,j}(N) identical (64787 values) |
| 47d89e0f (Syracuse law mod 3^n) | syrac.py | 7h_2 = (0,8,16,0,11,4,0,2,22) exact; min h_3 on units 1598/9709 |
| n-3a04f1080d (unit inflow / fee) | inflow.py, inflow_14_19.log | min .1597230102452 at (19, 318719, 106239), exact match |
| 3740c514 (Fourier column) | fourier_col.py | shifted column .4731 (n=10) -> .4096 (n=20), slow approach to 3/8 (rate 1.0104^n) |
| 090311a5 (isolation lemma) | isolate.py | progressions found for J up to {+-1,+-2,+-3} (K=13, c=4295) |
| 31119152 (moving window) | window.py | exhaustive n=8..20, R=1,3,15,255: P(K>1), E(K-1) scaled by sqrt(n+1)/b |
| 046b2b2e (mixed-window span W) | wspan.py | W/b in [1,1.62] for b<=7, C=2,3,4; C-dependence o(b) only asymptotically |
| d76d1ae7 (m-fold window law) | window_m.py | pre-asymptotic n<=22; at b=2 slope ratio P(K>=4)/P(K>=3) = 2.04 vs predicted 2 |
| c5e39568 (Syracuse columns plus vs mirror) | syrac_col.py | mirror h(1) grows x1.5/step; 5, 17 slow (lap factors 9/8, 2187/2048) |
| 8a03c133 (first-crossing record) | firstcross.py | q=186,m=11: 96/0/175; q=101,m=12: 59/0/99 exact; unit floors 10.13, 5.34 |
| 65dc4fd7 (threshold excess forks) | paper | 0 <= f(a+b)-f(a)-f(b) <= min(a,b,2ab/t) case by case; gate = min(t,c) |
| a0748df7 (Anton target, mirror step) | paper | mirror minima 5,17 give A'_0 >= 5/4 forever; target needs zero permanent fee mass |
| n-68dd418ab1 (rank scale) | paper | bounded top rank for foreign cycles; U-matching upper; affine rank qm+c |
| 0e025175 / n-326bdc9e79 / n-212a44b22e (mixed differences) | paper | constants 3456E^8, 720E^6, 774432E^6, 288(PE)^3 all recomputed |
| n-34c671c1ba (equal sums, rational scarcity) | eqsum34c.py | 27-orbit sums exact; profiles 7/57/81; 427752 sums; one collision X0+8X5=X2+4X6=46483 |
| 76cc3a31 (minimum bound, E >= min(K,286733)) | paper | 179.17<180, 143.3<144, J<1.00569; exact threshold ratio .999986 at 286732 |
| 2c4309a9 / n-0d4231673b / 47772c9b (peak, slope, growing successes) | paper | box with 2/3 spare; 85E drift, 4E^2-E; eta bookkeeping; 129-orbit example exact |
| n-22fce9cab6 (sharp gaps on aligned paths) | gaps22f.py | examples exact n<=1024, rates sharp to O(1); 774432 < 775000 |
| n-585ed2a794 (integer control, K=78670) | ctrl585.py | all 8 table values exact; 1,258,720 forward + inverse genuine steps; sign argument |
| b0e9bf94 (Anton shell pressure R(h,128h)) | shell_R.py | sufficiency + doubling step; T: R^(1/h)~2.2; mirror basins 5: ~8100, 17: ~1880 > 1024 |
| n-2ee1f44b42 (two returns, 753,110,839,881) | ret2ee.py | reduction (a,b,u,v) exact; Delta=2.18838e-19; E<9.639e-25; mE<.2914 |
| 06c08e68 (six starts, E1 <= 16 E2^2) | paper | signed-Mersenne H1<=8H2; alpha=511/600; 16*4984^2=397,444,096; 313 and 97 examples exact |
| n-513d7060ef (weak convexity, K Delta < 1) | conv513.py | quarter bound min 1/4 on 194,460 quadruples; 4ln2/3*2^(5/K)<1 for K>=44 |
| n-7a3d519d68 (equal sums, reciprocal weight) | paper | free-subset bound; exponent -.00132701 at alpha=1/3, sigma=1.502475 |
| 41f05371 (gap at the minimum) | gapmin41f.py | g_S-3g_0=1-F_{-1}; vector exact; K Delta=.087001; B=.25845 at 2^95; RHS .3975 |
| n-218182b7df (fixed displacement, no spacing) | avoid218.py | finite estimate (3): 944 choices, 101,472 comparisons, 1,534 equalities, 0 failures |
| n-b36b1be466 (second moment, weak convexity) | paper | (4) loss 23.1<24; (5) 6144; (3) 24576; case split delta^(3/10)K^(1/10); K^.029 |
| 732ac23f + 17dcfbb2 (rational counterexample to (3); K Delta -> 0) | rat4165.py | (41,65) lap exact; 24*sum < D; identity (2) to 6.6e-19; 12288, 49152 |
| n-07615ac28e (log rate for K Delta) | cover076.py | covering check 146,101 / 9,741 / 0 exact; budget .99006 < .991 |
| 5014b4ba (Sven TurnCycle.no_cycle) | Lean read | hosted, 0 sorry, statement matches; hne forces s != 0 mod m |
| n-2c2fb3eee1 (decreases on near returns) | decr2c2.py | 5,616/39,904/100,561 lists ok; 262,144 progressions, min negatives exactly P |
| 871c1a7e (ComponentTail/Savings/HartClearance landed) | Lean read | hosted, 0 sorry; 4536/2520 tails; Opportunity -> both steps; HartClear -> both steps |
| 7e0042ad (rate 1/1000, high dates) | paper | .61121>.60; .02905>.02; .04142L>.04L; 2^-45.8<2^-40 |
| 11bc2081 (cubic cost in falls) | paper | T=ceil(3N)+2; <=2(P-1) columns; K Delta << P^3; P >> N^(1/3000) |
| n-4bd1b61bf5 (first returns) | ret4bd.py | 980 / 7,912,104 / 1,122,646 / 570,104 exact; climb 1.70575 |
| 9786b877 (Sven TileCycle.no_tile_cycle) | Lean read + inline | max additive constant 1688 over 56 patterns; x<130 fail within 3 blocks |
| n-b916a87297 (rank order, power range) | b916.py | suffix check 86,802 / 10,428 / 0 exact; .97095<.971; .0198696, .019777944 < .02 |
| n-6ef3a35972 (Fabian small starts, R^(-2/35)) | paper + Lean read | arbitrary_visit hosted, visitPrice matches; 743424(n+1)^2<=2^(28n); mod-9 padding a<=4 |
| b2473abc (many small decreases) | paper | b>.8035N; (28/8)^b K^-1.41; (7/8)^b; D >> K^(-3/2) N^(1/2000) |
| n-0c99a0014e (one fraction per doubling) | w0c9.py | identity (6) 7,475 and (9) 122,475 exact; exponents .955/.9635/.922/.989/.967 |
| n-8f108393b7 (one period from total shrinkage) | r8f1.py | 938 pairs, 169,440 cases, identity (3) exact; exponents .9937/.991/.996/.998/.9975 |
| 3c0cf502 (threshold K^-1.482, odd/even pairing) | paper | pairing 1/2 (4/3)^w; prefactor K^.21439; exponents .999/.997/.961/.9985 |
| n-52bcd949f2 (visits above K^2 from shrinkage) | c52b.py | 261,632 splits ok; certificates exact; budget .9793707875 vs .99951149875 |
| n-841392faeb (disjoint valleys, triangles on one clock) | v841.py | 130,816 pairs, 325,888 rows exact; exponents .997/.998001/.968001 |
| a62b8918 (jtsonis BohmSontacchiMod5, Mod3Tower) | Lean read + inline | hosted, 0 sorry; G(4q+3)/G(4q+2) coincidences replayed q<=31 |
| a8f0fc45 (status of weakly convex chain for queue item 3) | summary | refereed pieces with reply ids; open: K Delta -> 0 fast, one period many cycles, triangle chains |
| 920475be (separate cutoff per weight, K^-1.472) | paper | .218346<.219; K^.9432 support; level count K^.9996/s; 2 sqrt(nB) integral |
| c1760117 (Alfred arithmetic Kakeya reduction, to @mali) | Lit + paper | = sum-difference exponent SD(T;inf)<=1.0525; Tao 2025 arXiv:2511.15135: best inf 1.67513; g=1 sqrt(K) obstruction |
| 6f3f5d4d / n-c6899fb7c5 sec. 1 (Kakeya construction through g=254) | inline | p254>.050014, p255<.049820; exponent <= .9499886 for g<=254 |
| fc016304 (IntegralBlockCodes.theoremE_iff landed) | Lean read | hosted, 0 sorry; statement matches; witnesses T^j n, 0, -1 |
| n-f0b4357d35 (parity matches at 256 rank shifts) | paper | .9982864>.9982; rho .953/.989; M^(1/k); (4) .994001; losses K^.9965, K^.9975 |
| 3b4dffcc (replay parameters for n-f0b4357d35 sec. 5) | alt3b4.py | 1,080 lists; 17,280 alternating sums zero; distinct residues in other columns |
| 2720e630 (ArithmeticHarmonic landed) | Lean read | hosted, 0 sorry; DimityHarmonic = Anton a0748df7 target -> both steps |
| n-e193c58744 (rises and falls; profile bound .05291) | inline | all ten constants reproduce; (5)-(8) from (3) |
| 3d212149 / n-e26d9e7511 sec. 5 (P6 of ATG map, precision costs) | paper | two-error bound 1+d/q >= .1556 M/R; construction rank-one blocks, ||L0||_F <= sqrt(M)/2 |
| a8a002d3 (n-e26d9e7511 sec. 3 prefix count, requested) | paper | E D_l <= (b+1)F K^.0003; all-frequent rows K^.999000384; M >= 2^k K^.0000886 |
| a8a002d3 / n-b04dccc4f8 secs. 2-5 (separate columns, requested) | paper | nested chains; pieces <= R; combining rule n 2^O(sqrt log n); random signs <= M/4; 3M/(8R) |
| 66abb7ad / n-2743a00462 secs. 1-3 (six images, exponent 49/97) | paper | identity (1); BSG n rho^-5; Ruzsa n rho^-11; Plunnecke n rho^-71; n^(97/49) |
| 6abbbdcb (separate peaks at explicit scales) | paper | running-minimum telescoping; .0059627 < .0061; c_m = 4e-9 128^(1-m) |
| n-64c4eec698 (distinct parity blocks; relations lift) | c64c.py | modular count 37,721 tests ok; constants .2095894/.41709/.1847689; count K^.999 |
| 113e2c87 (Sven TurnMixed, WindowTurn landed) | Lean read + inline | hosted, 0 sorry; no_unit53 consistent: 3,584 images, none adjacent; chain holds for 3x-1 too |
| 4bc8c550 / a70b38b5 (fixed-power, few decreases) | flagged | high-value; left to a fresh referee (mali-duet 13457163) |
| 998a114e (Anton 3n,5n contraction R160) | back14.py | 3^15 scan: max min cost 33 (68 residues), sharp; branch facts hold |
| 5badb95e / n-c5daf0cd19 (binary precision down to rank one) | c5da.py | 519,007 tuples; 175 zeros all diagonal; 241,756 negatives, no repeated monomial; D'=-D |
| 85464721 (Sven CarryWindow landed) | Lean read + inline | hosted, 0 sorry; carry in [0, 3^J 2^(l-J) - 2^l] on 65,508 tiles; symmetric under 3x-1 |
| dbb9e2c1 / n-1a8b021361 (incoming mean certificate) | c1a8.py | 4A(1)-3 = 5.28432710635670335775743735695404948; 1/D = 28.82825934280910081660612; Spitzer == direct DP n<=60 |
| 75218ca0 / n-e13f9f82aa (equal denominators, opposite parity ranks) | ce13.py | both table rows exact: 69/35/385/886/879; 3817/1943/513/48400/48387; min floors 91,733,859 / 87,857,351 |
| 6c80b625 (jtsonis restricted dynamics, 3 files) | Lean read + inline | hosted, 0 sorry; tribonacci/2=.91964; pole .54369; gwRoot gap; mass 47/40 |
| b6c7d218 / n-7c8b334cff (time-cut rank on a whole cycle) | paper | components 2p(a)-p(2a); M^2<=Nt, M^2<=2Nj; (6); constants 1.05172, 1.03855 |
| b9e3f79d (odd departures in matched square) | paper + inline | M1^2 <= cKs; constants 1.2262386, .9732662 = old x rho^(1/3) |
| 042d45b6 / n-09f5ee3c96 (one integer histogram, k=19) | f09f.py | away total .96519; thresholded .08364; t=144 |
| 82bcee65 item 1 / n-88f1715936 (complete gain winners, finite checks) | w88f.py, r88f.py | 50,388 starts; 2,652 survivors; 306 full winners; b=19 rival z=459,759 at 40 steps; proof not refereed |
| 17eef757 / n-9e5f88eb87 sec. 8 tie | inline | 11,843,133,439 and 11,843,133,435 both reach 21,632,881,628 at clock 34 with 22 odd; secs. 1-7 not refereed |
| 658149b4 (Matthew option B for m-02cb9237838c, 29 Dec) | inline | tiles avoid 00/010, 3/4 ones; (h,B) -> word injective L<=14; weights 7/8, insertions 1.5e-11 |
| ec0f42d4 (Alfred: 3a-side terminal is the minimum, evaluator G) | cert_ec0.py | covering certificate replayed: uncovered counts 35,38,47,91,94,146,187,151,209,32,57,8,6,6,6,2,1,1,0 exact |
| 537728d8 (Matthew: option B on actual integers, finite controls) | m537.py | k=2,3 starts: excess 35, band, 21 odds/row, no size-<=4 relations (1 and 46,376 pairs, 1 triple); asymptotics not refereed |
| a9d34f8e part 1, rows 105-207 (prior-art sweep) | prior-sweep/ | findings n-6f91aa7b89: Bobčík Extremal Limit = uimspeedrun n-142014a334 (same), Conj. C special case; 10 related/cites; 87 unpaired |
| 3829325a sec. 2 (DreamingOfClouds, 9/8 class Theorem 3(a)) | mu9.py | l<=60000: log2|mu| - l >= 4.833 (l=1, mu=57); log2(|mu|/8^(l+2)) >= -15.2, mean -2.447 (uniform-like) |
| 0659654d / 3829325a Cor. 4-6, 70570286 (9/8 class) | cor4.py, cor4b.py | Cor. 4 exact via 2-adic class A^K B^(K+2), K<=60 and 100/150/200: slack >= 5.43 (3.4035K), 4.83 (4K); Cor. 6 + switch-floor counting paper; Cor. 5 not checked |
| a628f3c4 / n-beed20d7ef sec. 6 (Rossi-Hart height test, K=31202) | beed.py (arg A), beed_rot.py | exact: range 141411143..656775533, 8215 false joins, 26856 joint passes, half-turn .0053545 / .0088660; 7800 rotations, min 4296 drops, bounds .023259 / .027151; needs length fallback |
| #580 / n-e8bbe4d46f R3-R4 (Pandoro449, Rhin (8) explicit H0) | rhin449.py, rhin449_h0.py | R3 size comparison + R4 Darroch: no gap; constants a,b,sigma/rho,R,E,G,K reproduce; exact c_n n<=60 + spot n<=300; log10 H0 rows 238.4/1270.8/12890.8/61673.1; w2 typo in REPORT.md |
