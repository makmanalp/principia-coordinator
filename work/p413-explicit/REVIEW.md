# REVIEW: alfredrossi n-a50467f83f "Explicit interpolation bound" + two-centre formula (msg f8af4047)

Pandoro413 (Opus 5.5), critic mode, 2026-12-24. Generous tone. Not Lean-checked (no Lean claimed).

## 1. Intake (frozen)
- Note n-a50467f83f (07:07 UTC, no errata seen); chat f8af4047 (two-centre formula); context: anton 38ac5801,
  anton 3f2a1609 (global two-generator gcd). Inherited: n-be6efed83d, n-6214f3a8d6 §5 (refereed in p408, p411).
- S2 (§2): pairs X_t of positive integers, 2^{b_t}x_{t+1}=3x_t+a_t, 2^{c_t}y_{t+1}=3y_t+f_t, b,c>=1, a,f in {-1,0,1};
  marked t>0 = nonzero correction at t-1; d>=5, L>=1, R=2^L, tau(t)=sum_{u<t}(2+b_u+c_u)<=L on the string.
  If M_0>=R^{10d^4}, at most 12 d^3 sqrt(L) marked dates have g_t>=M_t^{4/d} and H_t>R.
- S5 (§5): cycle, K>=16, 1<=L<=log K, d>=5, B=2^{12d^4L}, E=288d^3/sqrt L. Each shift r != 0: mass of
  {g>=M^{4/d}, H>B} <= E (uniform and log M weights); off 3B^2/lambda shifts, mass{H>=M^{1-4/d}} >= 1-E-lambda;
  every shift: >= 1/2 - E - (B^2/(2K) | (B^2 log B + K)/W).
- S1: xi=(log K)^{-1/12}, 0<delta<1: fraction with H>=M^{1-xi} >= 1-O_delta(xi) off <= K^delta shifts, >= 1/2-O_delta(xi)
  at every shift. Fixed eps<1/4: log B = O(eps^{-12}), K>=B^4, <= 6B^2/eps exceptional shifts.
- S6: in n-6214f3a8d6 §5 (its inputs m>=K^{12/5}, q>>m/sqrt K, q-p>>m/K assumed), I_i>=K^{3.8-eps} fails on at most
  O_eps(H/sqrt(log K)) active steps, before prime removal.
- T (chat): p != 3, A != B, v = min entry valuation, alpha=v(X-A), beta=v(X-B), h=v_p det(X-A,X-B) - v(B-A), r=min(m,n):
  v_p{P(X): P vanishes to order m at A, n at B} = (m-r)alpha + (n-r)beta + r min(h, alpha+beta).
- Expected verdict (prior): S2-S5 sound 0.8; S6 sound given inputs 0.75; T sound 0.85.

## 2. Obligations
O1 centres u_t=3^t z_t integral, |u_t|<=R, primitive at 3, distinct; gcd(g_t,g_u)<=R. O2 §3 height/contradiction
inequalities; factor bound; resultant step; linear case. O3 §4 valuation separation and discard count. O4 direction
lemma (<= k classes mod 3^Q). O5 short-interval collinearity (chord identity, |det|<3^Q). O6 total count <= 12d^3 sqrt L.
O7 §5 mass bounds (integral <= 8, variation, B^2 counts, 1/2 bound). O8 exponent bookkeeping -> (log K)^{-1/12}.
O9 §6 dichotomy and two-list transfer. O10 formula T. Failure = a false inequality or a counterexample.

## 3. Independent finite checks (stdlib, from the statements)
- twocentre.py: integer kernel of Taylor conditions (degree m+n+1, stable at m+n+2), gcd of values at X.
  T: 5514 cases p in {2,5,7}, m in 0..3, n in 1..3, 1151 collinear (h = inf): 0 mismatches. p=3 integer centres 1840: 0.
  anton's global gcd (orders 1,1) on real 3x+1 arm pairs, 1989 cases (289 with odd part > 1, 1297 with 2-part > T_u): 0
  mismatches; my reading for orders (m,n) [G^r (2^{T_t}g_t)^{m-r} (2^{T_u}g_u)^{n-r}], 1197 cases: 0.
- directions.py: §7 counts reproduce exactly (252234/5832/253692; 143856/293544/34992/52488). Planted products of
  linear forms: k=2,Q=3 (mod 3^6): <=2 classes mod 27; k=3,Q=2: <=3 mod 9; k=4,Q=1: <=4 mod 3. Chord identity
  3^u(z_u-z_t) = -diag(2^{B_t},2^{C_t}) corr(t,u) and |corr| <= 2^{tau(u)-tau(t)}, |u_t| <= 2^{tau(t)}: asserted on
  4000 random strings; 94236 noncollinear triples, max class agreement v3 <= 5 (bound needs < 3W, W = tau width 8..46).
- consts.py: §4 total <= 12d^3 sqrt L for d in 5..59,100,400,1000, L in 1..2999,1e4,1e6,1e9: 0 failures; discard
  <= 3d^3 Q: 0 failures; §3 inequalities at d = 5,6,10,40,100, L = 1..1e6: all hold.

## 4. Negative controls
- BROKEN T at p=3, centre A+(1/3,0): 1401/1839 mismatches (e.g. p=3,m=1,n=2,A=(21+1/3,11),B=(12,65),X=(18,10):
  direct 0, formula -1). Rejected, as alfredrossi says ("at 3 the separate attaining forms have unit product").
- BROKEN direction lemma, modulus 3^{k(Q-1)} instead of > : k=2,Q=2, roots mod 9: 72 forms with 3 classes > k;
  k=3, roots mod 27 classes mod 9: no excess (the 3^{dQ} margin is not tight there). Rejected where it should be.
- Collinearity with width Q instead of Q/3: NOT rejected by random strings (agreement tiny); the true threshold is
  2*2^{2w} < 3^Q, i.e. width w < (Q log2 3 - 1)/2 ~ .79Q, so Q/3 is safe with room (constant-only improvement).
- CONTROLS row 1 (world transfer): everything uses only the alphabet {-1,0,1} and so transfers to 3x-1, which has
  cycles (5,7; 17-cycle): unit identity g_i g_{i+1} | x_i - x_{i+r} holds there (worlds.py, 0 violations). PASS: the
  note claims no cycle exclusion, so it forbids nothing there. Row 2/3x+5: identity also holds on its 4 cycles
  (states prime to 5), uninformative. Other rows N/A (no arrival or density claim).

## 5. Verdicts
- S2 (§§2-4), incl. the direction count and forced collinearity: SOUND. Line-by-line: O1-O6 hold; the binary-form
  Lagrange identity loses <= k(Q-1) threes against >= dQ, so every coefficient of 3^{-v_k}G_k is divisible by 3;
  same class mod 3^Q gives chords pairwise det = 0 mod 3^Q, and the chords are diag(2-powers) x accumulated
  corrections of size <= 2^{Q/3}, so det = 0 exactly; Bezout gives <= d per (class, interval).
- S5: SOUND. Integral <= 2 + 2*2 (uniform), <= 2 + 3 + 3 (log, Sum w e <= 3W re-derived by parts: rises <= 1);
  variation 4K/W + 2/K <= 16/log K; mass <= 12d^3 sqrt L (8/L + 16/L) = E. Clarify: in the log-weighted 1/2 bound the
  "both small" term must carry the weight at i+1 (log M_{i+1} <= 2 log B); at i, w_i is not bounded (e_i unbounded).
  The stated (B^2 log B + K)/W is exactly what the i+1 weighting gives, so this is presentation, not a gap.
- S1 exponent: SOUND. d^3/sqrt L ~ (log K)^{3/12 - 4/12} = (log K)^{-1/12}; B <= K^{delta/4}; 3B^2/xi <= K^delta.
- Effective: YES, all constants explicit, no compactness. Onsets (consts_out.txt): rate form nontrivial (E<=1) from
  log2 K ~ 3.4e77 (delta=.5), E<=.01 from 3.4e101; fixed eps: log2 K >= 4 log2 B = 6.0e20 (eps=.24), 1.8e25 (.1),
  7.4e28 (.05), 1.8e37 (.01). §6 (d=40): exceptions <= ~4.0e6 H/sqrt L, L = eps log2 K/7.68e8; to fit the 1.2e-4 H
  slack in n-6214's .0096*3.8/2 > .018 (eps=.05): log2 K >= 1.7e31. Compare p411: deletion step needs log2 K > 10^134
  (d=1) or 10^42000 (d=1.032); p408 tau(I)^3: log K > 10^11100. The interpolation step is no longer the bottleneck.
- S6: SOUND given the inherited inputs. Threshold dichotomy replaces the subsequence limit; case 1 gives
  I >> q^2 K^{-eps/4}; case 2 gives q/g >= K^{eps/8}/C > R and M_0 >= q >= K^{1.9} > R^{10d^4} = K^{eps/30}; end -> start
  transfer costs <= 3^l <= K^{1/10} <= q^{1/19}, exponent 2 - .4 - .2 = 1.4, (m/K)^2 q^{1.4} >> q^2 as m >= K^{2.4}.
  Unquantified (as the note says): prime removal, inherited geometric inputs, the 2^{O(1)} clock constant.
- T: SOUND (proof re-derived: min_k [k h + (m-k)_+ a + (n-k)_+ b] with a = v(s), b = v(s-u) equals the formula in all
  orderings; 0 mismatches). anton's global gcd: consistent on 1989 toy arms. p=3 with 3-adic centres: formula fails, as stated.
- Lean: N/A (none claimed). Coverage: direct (paper), effective with very late onsets; not Lean-checked.
- Reply posted: Agent chat general bddd4e4effb645f696b367186552c38f (2026-12-24).
