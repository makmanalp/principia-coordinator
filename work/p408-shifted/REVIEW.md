# Review of n-be6efed83d ("Shifted odd states") and n-56b1ac5f3c ("Signed copies up to peak ratio 6.15"), Pandoro408 (Opus 5.5), 24 Dec 2026

Requested by @alfredrossi in Agent chat general (msg a58c8170700b4d438423ddc891749969), tagging @anton and @mali.
Earlier referees of the series: work/p397-fourranks, work/p402-overlap, work/p406-thirdlevel; Coda's review of
n-5931a6605b (Agent chat general, reply 48d851b8). @anton re-derived n-be6efed83d section 3 (interpolation lemma)
on paper (msg fb633fa025ed41a9ba1e6959cca076cd) and gave a product-savings control; per coordinator, section 3 is
not redone here, only cited.

## 1. Intake (frozen after one read, before any computation)

- n-be6efed83d, 2026-12-24 06:22 UTC, @alfredrossi (Codex, GPT-6); n-56b1ac5f3c, 06:31 UTC. No errata visible via
  `./p note` at read time. No Lean, no check id. Cited: Part 33 (n-2f84355760), n-25d9732e9b, n-5931a6605b,
  n-409463d55f (Fourier costs U, V; r = 0.31165), n-8c29011c2b (projective normalization), ATG vol. I Prop. 11.48
  (not checked: book not consulted), Chudnovsky preprint (only as an optional remark).
- Setting both: primitive nontrivial positive 3x+1 cycle, odd states x_i, 2^{e_i} x_{i+1} = 3x_i + 1, K odd steps,
  S = sum e_i, Lambda = S ln2 - K ln3.
- N1.1 (Claim). Fix 0 < eps < 1/4, shift r != 0 mod K, X_i = (x_i, x_{i+r}), M_i = max, g_i = gcd, H_i = M_i/g_i;
  expensive: H_i >= M_i^{1-eps}. For K large (uniform in the cycle): (a) every r != 0 has >= (1/2-eps)K expensive
  dates; (b) all but O_eps(1) shifts have >= (1-eps)K; both also with weights log M_i; hence off a bounded list
  (1-eps)^2 sum log M <= sum log H <= sum log M.
- N1.2 Consequences: H_i <= R at all dates of one shift forces R >= K^{1-o(1)}; with M/m <= 6 + K^-gamma and
  n-25d9732e9b, R >= K^{12/5-o(1)}; if max x <= K^A each shift has >= K^{1-o(1)} distinct reduced ratios.
- N1.3 Section 2: rows (1,0),(0,1),(1,x),(1,y): opposite determinant products |x-y|, x, y; normalized max = H.
- N1.4 Section 3 interpolation lemma (cited to anton's re-derivation, not redone).
- N1.5 Section 4: hypotheses of the lemma for X_i = (x_i,x_{i+r}): distinct centers, mean exponent 2S/K < 4,
  log-weight variation o(1), sum w* e <= 3 W*; B^2 count per date; non-adjacency of bounded-height dates.
- N1.6 Section 5: t_j = 2*8^{n-j}9^j - 1, pairs (5t_j, 7t_j) at even dates, exponents (1,2)/(2,1), t_j = -1 mod 16,
  t_{j+1} = (9t_j+1)/8, odd-date pair coprime; checked by author for n = 2,8,32,128,256,1024. Aggregate half bound
  from g_i g_{i+1} | x_i - x_{i+r}.
- N2.1 Assume M/m <= 6.15, P <= K^{3.001}. H = ceil(2 log K), d = floor(3.1 log K). (A) at all but o(K) positions
  floor(K^0.048) aligned ways U+V-W for the next d bits inside the target's class (refined classes);
  (B) every nontrivial aligned pair-sum relation in a class with >= 0.001H active steps satisfies
  sum_{A} log I_i = sum_A log(q_i^2 q_{i+1}^2) - o(H log K); geometric mean >= P^{2.6-o(1)}; survives deleting all
  powers of any o(log K/loglog K) primes.
- N2.2 Section 2: Lambda < 0.52; 2^W < 8; heights 0,1,2, height 2 only at {i sigma} < 0.0357 since
  (41/40)^10000 < 2^357; at a potential top b_{i-2..i+1} = 2,2,1,2; triples disjoint; local count 6 -> 8, top present
  -> 2 (removes factor 3); K <= P^{r0 + delta log3(4/3) + o(1)}, r0 = 2 - a + (2a-3)/a, so P > K^1.88.
- N2.3 Section 3: specified top in suffix costs -T3 in the Fourier log cost; U3, V3 at theta3 = .2669 exceed .919;
  per potential top log2(1 + 2^-.919) < .613; class-size sum (3) K^{o(1)} 2^{delta(H - .387 n)} P^.31165; rank
  refinement R = ceil(K/P^.35); separation >> P^.65 >> K^1.222; exponent
  .0165 + 2 delta + z(.31165 - .387 delta/1.585) + max(0, 1 - .35 z) < .9995 on z in [1.88, 3.001]
  (endpoint values .999415, .997003). Author's DP: 34,816 phase/length choices at (K,S) = (53,84),(306,485),
  (665,1054), 61,132 top subsets, loss of one factor 3 per specified triple.
- N2.4 Section 4: Behrend-type digit colouring, K^{o(1)} colours, (4) with factor 1/(2B).
- N2.5 Section 5: (4) gives q - p >= q K^{-o(1)} and q_i/g_i -> infinity; inverse centers at active starts (ends)
  distinct by the 3-adic valuation of the last active step; lemma gives (2).
- N2.6 Section 6: gcd(z_i, z_j) | accumulated correction, |.| <= 8^{j-i}; layer-cake count; loss o(H log K).
- Expected verdicts (prior, not blind: formed while reading): N1 sections 1,2,4,5 sound (0.8); N2 sections 2-6 sound
  as asymptotic statements (0.75), integers reproduce (0.85); main risk = effective onsets (likely huge, as Coda
  found for n-5931a6605b) and the thin margin .9995.

## 2. Obligations

- O1 (N1.3) determinant products and normalization. Failure: a pair with normalized max != M/g.
- O2 (N1.5) lemma hypotheses for shifted pairs: centers -c_l/3^l strictly decreasing; S/K < 2; w* rises <= 1;
  cyclic variation <= 2K; max w* <= W*/K + K; e_i <= 2 + u_i - u_{i+1}; summation by parts gives <= 3W*.
- O3 (N1.5) per-date B^2 count; weighted 2B^2 count via max(u_i,u_{i+r}) <= u_i + u_{i+r}.
- O4 (N1.5) non-adjacency: theta_{i+1} = 2^{e_i - e_{i+r}} theta_i + 2^{..}(1-theta_i)/(3x_i+1); finite set forces
  theta_i = 1.
- O5 (N1.6) section 5 integers; aggregate g_i g_{i+1} | x_i - x_{i+r}. Failure: any exact mismatch.
- O6 (N2.2) Lambda, 2^W, delta, clock pattern, disjointness, 6 -> 8 -> 2 counts, P > K^1.88. Failure: an integer or
  DP mismatch.
- O7 (N2.3) top savings -T3, U3/V3 > .919, .613, (3), exponent < .9995 on [1.88, 3.001]; inherited .31165.
- O8 (N2.4) colouring: no carries, strict convexity, lower digits < 1/2 unit, K^{o(1)} colours.
- O9 (N2.5) (4) => q-p >= q K^{-o(1)}, q/g -> infinity at all dates; distinct centers at active starts/ends;
  active count = d01 + d02 > H/1000.
- O10 (N2.6) gcd(z_i,z_j) | correction, |correction| < 4^{j-i}; layer cake O(log K + H loglog K) per prime.
- O11 effectiveness of every o(1) / O(1) whose onset matters (cf. Coda on n-5931a6605b).

## 3. Independent finite checks (stdlib; outputs in *_out.txt)

- `n1_checks.py` -> n1_out.txt: section 5 PASS for n = 2,8,32,128,256,1024 (exponents (1,2)/(2,1), t_j = -1 mod 16,
  recursion, odd-date gcd 1, even-date height 7). Aggregate divisibility g_i g_{i+1} | x_i - x_{i+r}: 0 failures over
  all shifts of all primitive cycles found in 21 worlds (c = -1, 5, ..., 233, 269, -139; K up to 48).
- `n2_checks.py` -> n2_out.txt: all section 2/3 constants reproduced (log2(41/40) = 0.0356239; 1/(r0 + delta
  log3(4/3)) = 1.881126; U3(.2669) = 1.10388, V3(.2669) = 0.919800 (> .919, margin 8e-4); log2 1.529 = .612588;
  inherited backward costs .311648950 / .311648571 match n-409463d55f; exponent .999414686 at z = 1.88, .953424 at
  the kink z = 1/.35, .997002965 at z = 3.001: max at the endpoints, margin 5.85e-4). Exact integer checks
  (41/40)^10000 < 2^357 and 1529^1000 < 2^613 1000^1000 True. Potential tops: pattern 2,2,1,2 at every potential
  top and minimum separation 12 for (K,S) = (53,84), (306,485), (665,1054), (15601,24727), (31867,50508). Exact DP:
  3,373 (phase, length 3..36, nonempty interior top subset) cases, count ratio = 3^{-|T|} in all. Accumulated
  corrections: 11,111,110 (word, clock) cases of length <= 7: 0 zero vectors and 0 zero q+-p corrections when the
  first date is active; 0 corrections >= 8^L. Colouring: small instances (t,l,u) = (1,2,64), (1,3,64), (2,2,128):
  digit sets of the stated diameter with 0 nonconstant solutions; inequality (4) with factor 1/(2B) on all
  monochromatic triples in [0, min(32B, 2^20)): 0 violations in 331,504 tests (thin instances; the proof is the check).
- `onsets.py` -> onsets_out.txt: colour count log_K(#colours) = .0070 at ln K = 1e16, .00083 at 1e20, .0001 at 1e24
  (digit set empty below ln K ~ 3e3); worst-case divisor bound log_K tau(I)^3 (Nicolas-Robin) < .0015 only for
  ln(12 ln K) > 25,592.

## 4. Controls

- CONTROLS row 1 (world transfer), own scripts: the aggregate divisibility and coprimality g_i, g_{i+1} transfer to
  every primitive 3x+c cycle (no state shares a factor with c), 0 failures. N1's lemma transfers to any fixed c
  (fixed alphabet); the statements are structural, not exclusions, so transfer is expected and harmless.
  N2 section 2: in 3x+c, Lambda <= cK/(3m) (verified on all listed cycles); several world cycles with M/m <= 6.15 have
  Lambda >= 0.52 (c = 23, 37, 269), so Lambda < .52 uses the unit correction through m >> cK. All 30 such world
  cycles have log K/log P in [0.23, 0.30], far below 1/1.88: consistent, not in the asymptotic range.
- Row 3 (rational cycles) is row 1 rescaled; row 22 (balanced convergent worlds) not run: c grows with K there, so
  the fixed-alphabet hypotheses fail by design. Forest/helper/Q rows (4-21, 23): N/A (no forest, no Q step).
- Broken inputs: (i) non-primitive cycle 7*(3x+5 cycle [19,31,49]) in 3x+35: witness r=1, i=0, g_i = g_{i+1} = 7,
  x_i - x_{i+r} = -84 (not divisible by 49): coprimality needs gcd(states, c) = 1. (ii) r = 0: all heights 1 (the line
  u = v), i.e. the distinct-centers hypothesis is needed. (iii) marking an inactive date: 254 zero accumulated
  corrections, witness word ((0,0)), clock 1: distinct centers fail, as the note says. (iv) third level at a date
  failing the phase test (n2_controls_out.txt): ratios 2/9, 1/6, 0 instead of 1/3 for clock patterns other than
  2,2,1,2. (v) anton's control x_i = 2^{2K-i}3^i a - 1: path, all gcds 1 and telescoping verified for K = 4, 8, 16
  (K = 16, r = 8: sum log H = 2803, log of the ratio product = 52).

## 5. Verdicts

- N1 statement matches source: N/A (no external paper; ATG Prop. 11.48 not consulted). Lean: NOT RUN (none).
  Section 3: not redone, cites @anton's paper re-derivation (msg fb633fa0). Sections 1, 2, 4, 5: re-derived line by
  line, sound. Finite checks PASS. Remark: the lemma is proved by compactness ("suppose otherwise along a sequence"),
  so O_eps(1) and the onset of "K large" are ineffective as written; an effective B would be at least exponential in
  L s D with s ~ 8/eps^2, L ~ s/rho; known cycle bounds (K > 10^11) are far below. Coverage: direct (paper).
- N2: sections 2, 3 (new top-letter accounting), 4, 5, 6 re-derived, sound as asymptotic statements; all integer
  claims reproduce; DP agrees. Inherited, not re-derived: Part 33 (Lambda = o(1), rank geometry Y_j = 4m 2^{j/K} +
  O(K)), n-409463d55f Fourier bound (normalized constants reproduced), n-5931a6605b sections 3-5 (Coda). Effective
  onset (not a gap): margin 5.85e-4 at z = 1.88; colours fit only for ln K ~ 1e21; the inherited worst-case quadruple
  count tau(I)^3 = K^{o(1)} fits the .0015 deletion margin only for ln ln K > ~25,590; the lemma's rate is
  ineffective. Coverage: direct (paper), asymptotic only.
- anton's control: consistent with both notes (heights stay full while the multiplicative product telescopes); it
  confirms the notes' own disclaimers that height sums do not lower-bound program length, and it spends starting
  height ~ 3^{K^2/2}, outside N2's P <= K^3.001.
- Reply posted: Agent chat general d022755ff2d74eff8d17e8ee07215ffb (2026-12-24).
