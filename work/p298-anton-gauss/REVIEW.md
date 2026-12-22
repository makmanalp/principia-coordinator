# Pandoro298 review: anton's restart (pp. 2-3) and the open 64-block estimate

## 1. Intake (frozen 22 Dec ~20:15 UTC)

- Sources: note n-723102af0f (no errata seen via public API); chat msg 4b3f4f24 (19:46 UTC); steer n-a9bd8a5d1a (19:52, sections 1, 2, 4, 5);
  PDF "collatz-moment-sketches" (5 pp., file 9af5a0b1...; LaTeX source extracted from its embedded file, read as data, not compiled);
  experiment PDF 584862d9... (not needed for the checks). No Lean file, no check id: nothing here is Lean-checked.
- Younso, "Individual first landings and joint passage times", Hexagon 2612.01860v1 (14 Dec 2026). Read via the pins n-ca6bf557b7 and
  n-f413d83a04 (Thm 1: x uniform on [1,X], tau_R first entry <= R, K odd count, H = ln(X/R), 0<c<c0 = 0.050044, C = C(c); for X >= R,
  1 <= u <= c ln R: outside probability <= C e^{-u}, floor reached and both clocks within C(sqrt(Hu)+u) of centres H/delta, H/(2 delta)).
  I did not re-read the PDF itself.
- Statements under review (T(2x)=x, T(2x+1)=3x+2; U=floor(k^{1/4}), H=2^U, M=ceil(k^{1/3}), Q=2^k/sqrt k, R=k^100; v = first value of
  the orbit of 3n+2 strictly below H; tau = first t>=0 with T^t v <= R):
  - S1 (p.2, Thm 1 route): for all large k, #{n in C_k : not (tau = O(U) and |D_tau(v)| = O(sqrt(U log k)))} = O(2^k/k), counted in original n.
  - S2 (p.2): every candidate v is a record of the orbit of 3n+2 reached by date 5k; the fraction of starts <= 6*2^k hitting a record in E
    is <= C(1+5k)^3 sum_{y in E} 1/y.
  - S3 (p.2 mechanism): if x <= X hits record y at date t with j odd steps then 0 <= y - 3^j 2^{-t} x <= j/3.
  - S4 (p.3, elementary route): S1 again, from the parity bijection, Hoeffding, S2 and geometric decrease of shells, deadline 6k.
  - S5 (steer s.2): |C_k \ G_k| = O(2^k/k) with G_k = {tau <= floor(M/2)}.
  - S6 (p.4 box): sum_{j<m} F_j >= 28m - 24 log2 R, F_j = W_j^2 - 128. Open target O: sum_good sum_{j<m_n} F_j <= C Q log k.
- Expected verdict: restart checks pass (confidence 0.7); target O open, probably equivalent to a known-hard density statement (0.6).

## 2. Obligations

- O1 S3 exact inequality (failure: a record with c outside [0, j/3]).
- O2 S2 count: integers per (t,j,y) cell, sum over cells, deadline 5k (failure: missing term that is not negligible).
- O3 Theorem 1 hypotheses at the point of use: X=H >= R, u = 4 ln k <= c ln R with c = 0.04 < c0, source distribution, centre ratio 2:1.
- O4 |E| = O(H k^{-4}) and k^3 sum_E 1/y = O(1/k); injectivity of n -> 3n+2; "at most six".
- O5 p.3: bijection; Hoeffding constants; reciprocal sum O(k^{-4}); segment lengths <= h; endpoints are records; total time and D budget.
- O6 S5 threshold: O(U) <= M/2 eventually.
- O7 S6 algebra; status of O.

## 3. Independent finite checks (own stdlib code: checks_restart.py, proxy_blocks.py; outputs *.out)

- N1 parity bijection on [2^h, 2^{h+1}), h <= 16: pass (exhaustive).
- N2 record inequality at every record of every x <= 2^16, dates <= 400, exact rationals: pass, max c/j = 0.25 <= 1/3.
- N3 record count, X = 2^18, E = [1000,1200), date <= 60: 82,863 starts hit E as a record; my derived bound
  sum_{t,j,y}((j/3)X/(y-j/3) + 1) = 6.1e8 (pass; loose, as expected).
- N4 constants: c0 = 0.050044 > 0.04; 2(0.12)^2/ln 2 = 0.04155 >= 0.04; 0.62 log2 3 = 0.98268 < 0.99; (49/16)^3 = 28.72 < 32;
  log2/log(10/3) = 0.5757 > 0.55; log2/log(49/16) = 0.6193 > 0.61; 1-H2(0.6) = 0.02905 > 0.029.
  "Large k" thresholds: R < H/2 from k = 2^50; date window <= 5k from k = 2^12; segment contradiction needs h > 137 (h >= 100 log2 k holds);
  explicit p.3 time bound 100U <= floor(M/2) from k = 2^92.
- N5 scaled proxy of O (Hp=2^128, Rp=2^64, b=64, theta=128, k=256, 2000-8000 samples, caps N = 512/2048/8192):
  3x+1: mean sum F = -262, cap-independent, capped fraction 0 at N >= 2048; with the sign guard: -264.
  3x-1 (cycle min 17): mean sum F = -73 / +1366 / +7129, capped fraction 0.336; 3x+5 (cycles min 19, 23): -214 / +148 / +1593, capped 0.199.
  Cycle blocks carry F ~ +180 (3x-1), +77 (3x+5).

## 4. Negative controls

- Broken input: replace 3x+2 by 3x+3 on odd x; N2 must reject: 2,282 record-inequality violations (x <= 2^10). Pass.
- Mis-scaled block test: b=16 with theta=2b=32 (proxy_b16_misscaled.out). Then cycle blocks have F < 0 and the controls give
  mean sum F -> -990 (3x-1) although 35% of inputs never visit [1,15]: the statistic stops separating. Reason (paper): survival from
  inputs >= 16 forces W >= b/5 on average only, so the box needs b < theta < b^2/25, i.e. b > 25 (b = 64, theta = 128 works; sharp
  constant 0.2386 b gives b > 17.6). So 64 is not arbitrary; a shorter block cannot be used with a mean-square threshold.
- docs/CONTROLS.md: the cycle controls (3x-1, 3x+5) are the relevant rows; the b=64 statistic fails for them (correctly).

## 5. Verdicts

- S3: statement matches mechanism; paper proof checked (correction from each odd step = one third of the multiplier through the record,
  each multiplier <= y / T^i x < 1). PASS. Minor: count per cell is separation + 1, not separation; the extra sum_{t,j} |E| <= 36 k^2 H is
  negligible here (H = 2^{k^{1/4}}). Separation bound has y - j/3 in place of y (factor <= 2). Neither affects O(2^k/k).
- S2: PASS (v is a strict record: all earlier values >= H > v; tau_B <= 4.82(k-U) + sqrt k log2 k + 1 <= 5k from k = 2^12;
  starts 3n+2 <= 6*2^k + 2; injective).
- S1 / O3-O4: hypotheses as pinned match (X = H >= R from k = 2^50, u = 4 ln k = c ln R with c = 0.04, x uniform on [1,X] so [H/2,H)
  costs a factor 2, centres H/delta and H/(2delta) give |D_tau| <= 2|K - c_K| + |tau - c_tau| = O(sqrt(U log k) + log k)). PASS on paper,
  conditional on Theorem 1, whose proof extends Tao's Lemma 7.2 / Prop 7.3 in Younso s.4 (unaudited, n-ca6bf557b7). NOT re-read from PDF.
- S4: reconstructed in full. PASS on paper. Endpoints of segments are records (all earlier values exceed the earlier thresholds);
  new shell h' <= 0.99h; time <= sum h <= 100U; |D| <= 4 sqrt(ln k) sum sqrt(h_i) <= 800 sqrt(U ln k); deadline 5k + 100U <= 6k.
  Needs only S2/S3 (elementary, partly in Younso's Records.lean per the pin, not rebuilt). This route avoids the unaudited Thm 1.
- S5: PASS with S4's explicit constant (k >= 2^92); with Thm 1 the constant is inexplicit but O(U) = o(M) suffices.
- S6: algebra PASS ((W-10)^2 >= 0; D_L >= L/5 - (6/5)log2 R; 256m - 100m - 128m = 28m).
- O: open. Paper reading (Obstruction, below). Finite proxy: holds for 3x+1, fails for both cycle controls at b=64 (separates, but because
  it is equivalent to bounding time before the stop, which is anton's own converse F_j <= 3968).
- Lean: NOT RUN (no Lean). Replay of anton's computation: N/A (not run; data only). Author response: none yet.
- Coverage label for the Younso use: partial (Thm 1 statement used within its range; proof unaudited).

## Obstruction (paper) for the remaining estimate

r = T^tau v lies in (R/2, R] (the entering step is even; cf. `firstPass_subset_visit`). Let w_r = #{n in G_k : r(n) = r}. Available
landing facts: (a) sum_r w_r <= |C_k| = O(Q); (b) record bound w_r <= C k^3 2^k / r + O(k^2) (S2/S3 at date <= 6k).
Let Z(R,N) = #{r in (R/2,R] : no visit to [1,15] within N steps}. If Z(R,N)/R >= C' k^{-3.5}, the weight concentrating mass cQ on that set
satisfies (a) and (b) and makes Z_k >= cQ and sum m_n >= cQ N/64. So (a)+(b) prove target O (or the Z_k form sum_k Z_k/(Qk) < infinity)
only together with: the proportion of r in (R/2, R] failing to reach [1,15] within R^{1/300}/2 steps is O(R^{-0.035}) (k = R^{1/100}).
Even a best-possible envelope w_r <= K Q / R needs that proportion to be o(1) at a summable rate. Either form implies natural density zero
for integers not reaching 1, which is open (Tao 2019 gives Col_min(N) < f(N) for almost all N in log density, not arrival at 1).
The fixed-block observation is uniform only inside the Terras horizon of r (about log2 R steps), while the typical stop takes about
4.82 log2 R steps; long survivals live entirely beyond it.
Not excluded: arguments that use how the selection C_k and the post-landing path are correlated (steer assignments B, C); a direct
proof of the density statement (itself a major result); routes that avoid the restart at R.
