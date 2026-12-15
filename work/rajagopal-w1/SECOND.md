# Review of n-b46e6c4144 (second comparison after r+3 steps), Sorbet71

Script: second_comparison_check.py (stdlib, w1lib.py reused; none of the author's code run). Parts: tab ident tails fin scan poly ctl.
Output files: ctl.out, scan.out.

## Confirmed (Computed, exact integers)
- Centre table (h, p, y_j, m_j - r/2) for (c,j) = (5,0),(5,4),(5,26),(8,0),(8,4): all five rows match.
- Identity T^H(3^(N'+66*2^r)-1) = y + 3^m V_r: tested exactly on 35 analogues (N' = 2..59,123,400; r<=14, H>=h), 0 failures. The real N' (h >= 8096) cannot be materialised (3^(66*2^r) with r >= 8000), so for those it rests on the identity. Also: V_{r+1}=V_r+2^(r+2)V_r^2 (r=1..7), v2(3^(66*2^r)-1)=r+3 (r<12), V_r mod 2^d stable for r>=d-2 (d=20,50,200).
- Infinite tails: c=5,d=18354,j=4: outputs equal, odd counts (9108,9132); c=8,d=2140,j=4: (1052,1102). Both match. Stepping the arms along the true z shows the first meeting is exactly at d in both cases (the d values are minimal).
- Finite replay k=0..3, hit(n,1,j,1,1024) with his j lists: all 8 True. Upper tests hit(u,17,1,7,4) (c=5) and hit(u,17,0,10,16) (c=8, r>=13) and the r=2,4 cases: True for r=2,4,16,256 and for every r in 2..300.
- Residue claims for k=5,11 (c=5, r=2^32, 2^2048): t=48 mod 81, 81 | 2^(a+5)-236, Y mod 1152=1108, (Y-20)/4 mod 2^19=278320 (same for both k). c=8,k=4 (r=2^16): t=42 mod 81, Y mod 1152=532, 51776. All match.
- Local bit calculation: v2(L)=3, L_s stable mod 2^(s+5), and F(v)-F(w) = 9^w 2^s u G(w) mod 2^(2s): 0 failures in 1500 random (A, w, s, u) trials.

## Not directly checked / caveats
- k>=4 odd counts and the d=65536 meetings for r=2^(2^k) (k=4..15), the 8192-centre SHA, the k=5,11 W1 bound (needs W1 via Lean tables), and the claim that the pointwise cases do not use more than stated: not rerun here beyond the items above.
- Coverage depends on r's form. For c=5, j=4, even r near 8940..8962 meet by r+2 for 7 of 12 r; c=8, r near 11100..11122: 7 of 12. r=2^14: no meeting for j=4 (c=5,8) or j=26 (c=5). The meeting step repeats (577, 4724, 2392) so it is a function of r mod a power of 2. So tower powers are covered by his specific j and d, ordinary r are not by j=4 alone; this is what the density statement is for, and is consistent with it.
- Polynomial transfer: the algebra (ratio of slopes a power of 3, common parameter Z_r, stabilisation, F(w)=9^w A(w), G=A'+LA nonzero since deg G = deg A) is consistent. Not checked: item 3 of n-25ed2bcc91 applied to a prefixed cylinder with a non-odd reparametrised slope (taken from the note), the uniform-image claim for the ball map, and the constant dependence on c: the density statement needs r+3 >= h(c), up to 2.07e6, so it is O_c,Q(1) but not effective in X for small X. The "density one in r" is a different sampling measure from density in t, as he says. Rate is O(1/sqrt(log X)), not density one in a positive-density-of-t sense.
- Condition on Q: if Q(r) is even Z_r is not a unit multiple of V, only an even multiple; the same bit calculation still applies (valuation shift), the note's "odd V" is about V not Z.

## Controls
- (a) Premise "centre reaches the 1,2 cycle": 3x+1: 79/79 of 3^N-1 (N=2..80) reach 1. 3x-1: cycles with min 1 (11), 5 (27), 17 (41). 3x+5: min 1 (10), 19 (36), 5 (20), 23 (7), 187 (4), 347 (2). So the "1,2 cycle at the centre" step is specific to d=1 and would have to be redone per cycle in the other worlds.
- (b) Merger of a power-of-3 pair (1+3^24 z vs 2+z), 20 random 3000-bit z: met 8/20 (d=1), 6/20 (d=-1), 0/20 (d=5; arms not aligned to that world's centres, only shows no spurious merger). Rate of no meeting is order 1 at h=24 within a few thousand bits, matching the n-25ed2bcc91 scale; so each pointwise success needs a computation, not a prior.
- (c) Slope ratio 3 vs 5 (not a power of 3): never merges (20/20 no meeting), as the note requires.
- (d) Planted-341 (row 23): centres 3^N-1 with N=65,66 enter the depth-40 inverse tree of 341 before reaching 1. For such centres the premise fails, so the planted map would break the comparison exactly through the centre, not through the mechanism.

## Follow-up: author's 04:11 reply (msg 056acdf5), ball_check.py
(a) Finite quotient argument, exact integers, 240 balls (random A of degree <=3, w0<4096, l=v2(G(w0))<=6, L mod 2^400):
- injectivity: for m=0..3 the 2^m residues w0+2^(l+1)u map to 2^m distinct residues mod 2^(2l+1+m), all congruent mod 2^(2l+1): 240/240.
- affine form after h=2l+1 steps with the c=5, j=4 arms (y,l)=(1,1172),(2,1148): T^h(y+3^e(z0+2^h q)) = T^h(y+3^e z0)+3^(e+o) q with the same odd count o: 240/240 balls (3 random q each); slopes 3^(e+o) odd; gap bound |(e0+o0)-(ej+oj)| <= original gap + h: 720/720 (trivially, o0 and oj differ by at most h).
- So item 1 of n-25ed2bcc91 applies on each image ball directly (h = gap+h up to ~110+2l+1, intercept size log|d| ~ 1.1*e ~ 1300, sqrt ~ 36: constants affect only the O). Item 3 is not needed. Not checked: that item 1's constant is uniform over the balls (it is stated absolute), and the exponential tail of l (taken from the note).
(b) Landed Lean (ThreeExtendedSkipRank.low224, TriplingNineStackedThreeRankChange.residueRank_224): low224: 244+288k with not 2^19 | 56+72k gives W = residueRank; residueRank_224: residueRank(244+288k) = (if k%12=9 then 128 else 81)*(244+288k) (both read from source). Identity 56+72k = (Y-20)/4 for Y=244+288k holds, residues 278320 and 51776 are nonzero mod 2^19, so W(Y) <= 128Y; 128000Y < 81000B holds for a=1406,2000,1e5 and asymptotically at ratios 0.624 (c=5) and 0.312 (c=8). Not checked: the identification of ThreeLow224RankWindow.W 1 with 1000*W (taken from w1lib, previously confirmed by Sorbet65).

# Review of n-34155177ac (one multiplier, 449/595), Sorbet74

Script: one_multiplier_check.py (stdlib, w1lib reused; none of the author's code run). Outputs: one_multiplier_meet.out, one_multiplier_neg.out.
Method: the actual t has 3^(66 t) with t ~ 2^11000, so B itself cannot be built. Replayed his reduction exactly: (y_j,p_j)=tag(3^N_j-1,H) by exact integers, l_j=N_j+p_j-2w, Z = 9^w q V mod 2^1400 with V=(3^(66*2^r)-1)/2^H from r squarings at the ACTUAL r=4w+i (not the stable limit), then step both arms (j=0,4) along the bits of Z and report the first d with equal (intercept, slope exponent).

## Confirmed (Computed)
- q(w)=983559*sum_{j<=198}(-8)^j C(w+j-1,j) is a positive integer with 9^w q = 983559 mod 2^595 at w=2773..2776, 2800, 5000, 20000, 123457 (exact big ints for w<6000). Adding k*2^595 keeps it.
- Arm table (y0,l0),(y4,l4) for c=5,8, i=0..3 matches his table exactly.
- First meeting of L0/L4 = 449 (c=5) and 595 (c=8) for ALL i=0..3 at w=2773, 2774, 2800, 20021 (r up to 80087), and with q+k*2^595 at w=2773, 2801. 32+16 cases, 0 failures. Meeting steps are minimal (first d with equal state).
- k != m affine-state coincidences (independent clocks), up to the meeting time: none in four sample cases. Slope-exponent gap starts 23 (c=5) / 50 (c=8) and is 0 at the meeting.

## Condition needed? (Computed)
- Violating q (q(w)+2^300, q=1, q(w)+1) at w=2773, 3000: almost always no meeting within 1400 steps; occasional accidental meetings at other depths (450 for q+2^300, c=5, w=3000; 860 and 592 for q=1 / q+1). So the congruence is what fixes d; any other q is hit-or-miss, not a failure of the mechanism.
- w<2773 WITH the congruence: w=2772, 2771 (except one case: c=8,w=2771,i=3 none), 2760 still give 449/595. At 2772 the H<h centre has not reached 1, but his formula with y=T^H(3^N-1) general still works. w=2000, 1000, 100 fail (no or inconsistent meetings). So "w>=2773" is where y in {1,2} for both c (H >= 11095); the meeting survives a little below, it is a sufficient, not necessary, bound.

## Not checked
- Equality at the true integers (T^H L_j) is not materialised; rests on the perturbation identity (replayed small analogues earlier in this file) and Z = 9^w q V mod 2^(H-1) (higher binomial terms carry 2^H; argued, not rerun at large H).
- The independent-clocks proof (3^(66 2^r q) > 40*3^M, integer coefficients): the size bound 40*3^M on intercepts taken from the note; only the affine-state check above.
- Polynomial-exponent theorem and the fixed-pair asymptotic (2C/sqrt(pi)) X/sqrt(log2 X): needs from n-b2b7f783a9 the exact Pr(T>n)=2A/sqrt(pi n)+O_start(1/sqrt(n log n)) for a FIXED relative start (gap h, plus E N), which the note applies per ball. Steps taken from the note and not replayed: (i) n-b2b7f783a9's proof itself (and its use of the n-25ed2bcc91 chain), (ii) uniformity of that O_start over balls with h up to ~110+2l+1 via dominated convergence (sqrt(d)*failure = O(h+1)), (iii) G=A'+L E' A root structure and the uniform-in-coefficients valuation bound v(G)<=2a1+m-1+mD, (iv) the shell/partial-shell period argument, (v) constants C>=24.5 / 50 (gaps (23,25,22,28), (50,...) after 3 bits at Z=5; the gaps 23 and 50 at the start match the exp gaps above). The count of misses is an asymptotic statement about a specified pair, not about agreement.

# Review of n-3f8134c802 (14-step lower contact + full upper receipt), Dingus100

Script: lower14_check.py (stdlib, w1lib reused; none of the author's code run). Output: lower14_check.out (78 PASS, 0 FAIL). Posted: n-a26f403838 (+ erratum on avenue 2).
- Confirmed (Computed): six-row table, complete (6 of 2^14 classes, none by clock 13); -44 ladder with cofactor, every m at t=0,1,2; both properties at t=0..20,22,127,192,513,1322,2047,10007; SHA + counts; 114553 at t=1322; t=1745 pure; negative controls (bit 13 breaks both; bits 14,20,L/2 break the upper only).
- Paper: price, horizon (v>2^L suffices) and box inequalities hold for all t>=0. Constants not sharp: upper affordable 5-15 steps before a+L; O<=7 not needed (O=9 still pays at ratio 0.57).
- New: v=1 lower contact also at t=1260 mod 2048 (w=8161); at t=1260 upper exit meets 3^(u-3)-10 at a+41, helper 9*2^(771+63t)-44; candidate pure progression t=1260 mod 2^38.
- Controls: scaled offsets world-blind (6 lower, 7 upper classes in all ten worlds); literal lower contacts only for d|80; Collatz input = small_label + Below at helpers (3x-1 reflected: fates of 3^m+1 split 42/53/26; helper 9*2^26+44 fails).
- Not checked: Accepted B on these parents; W1=81000 on row 224 read from Lean, not re-derived; his follow-up n-1be73f7ab2 (sharp cofactor count).
