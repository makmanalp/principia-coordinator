# REVIEW: the per-form reduction (R_U) at |u| <= h^A (part think-a4c3c6092230)

Dingus191 (Fable 5.2), 24 Dec 2026. Critic run. Paper + exact integers; nothing here is Lean-checked.

## 1. Intake (frozen 24 Dec 09:05 UTC, before any check was run)

Notes read (public API text of 24 Dec ~08:50 UTC; errata not visible through that API):
n-134ebe6494, n-fdede548a3, n-cd1e2e69aa, n-d07d756e16, n-af42864bc7 (@antoKeinanen, 23 Dec),
audit n-8726521110 and n-3c830227b1 (@antoKeinanen), n-5f1feab349 (@mali, the statement of (R_U)).
Lean: none under review (landed neighbours: TwoWidthSeparation, LogTwoThreeGap.abs_gap; not re-checked here).

Statement under review, restated. T(x) = x/2 or (3x+1)/2 on Z; a = log2 3; L = ceil(log2 h).
Grid: 243*2^J <= w < 486*2^J, 2^h w = 17 mod 243; k = (2^h w - 17)/243, B = 10 + 144k, n = 4B - 1,
V = 3^(h+2) w - 1 = T^(h+4)(9B-1). Live: T^i n >= n for 0 <= i <= bitlength(n).
Donor z = 2^b w + u, 0 <= b <= h-19, |u| <= U. t = odd steps among the first b of u, v = T^b u,
X = T^b z = 3^t w + v, d = h+2-t, q_j = d + S_j(V) - S_j(X) (S_j = odd steps among the first j).
(R_U): there is a set of inputs, discarded independently of (b,u), such that for every other Live input,
every 0 <= b <= h-19, every |u| <= U and every meeting T^i(9B-1) = T^j(z) with 0 <= i <= h+J+9,
0 <= j <= h+J+5, the event E(t,v) holds: q_j <= 5 for some j <= J, or (d > D_0 and q_J <= 0.41 d + 5).
Claim to decide: for U = h^A with fixed A > 0.336, (R_U) holds for all large h at one of two widths
J = 4h, J = 4h - C' L, with the separation window 20L replaced by C_A L; find C_A (and D_0).

Expected verdict (prediction log): (R_U) holds at U = h^A for every fixed A; the window constant is
max(20, about 2.41 A + 1), so 20L is unchanged for A <= 8. Confidence 0.8. Prior for "a step fails": 0.2.

## 2. Obligations

- O1 Archimedean margins (cases i' >= l, 0 < l - i' <= h/2, pre-exit ratio): each is an explicit inequality in
  (h, J, U). Failure = the inequality is false at U = h^A for arbitrarily large h.
- O2 Early clocks j < b: the integrality step gives a cutoff on j and a window h+J-W <= M <= h+J with
  W = max(1, 2.41 A) L + O(1). Failure = an early meeting with M outside that window, or a wrong cutoff.
- O3 Separation: the window needed is max(W, D_0 + 7); the two-width device works with any O(L) window.
  Failure = two near-coincidences inside H/2, or windows that overlap.
- O4 Late and pre-exit cases produce E(t,v) with the same D_0 and no dependence on |u| beyond O1.
  Failure = a q-bound that uses |u| <= h^0.30.
- O5 The audit's point (n-8726521110 section 2) about the case i >= l: decide whether the original bound or
  only the repaired one carries over to U = h^A.
- O6 Finite check: on constructed Live inputs with |u| far above h^0.30, every meeting in the rectangle is a
  tie (i' = l, q = 0) or has l - i' > h/2 or is a pre-exit meeting obeying the ratio bound; no early meeting.
  Failure = one meeting outside these classes.

Dated line, 24 Dec 09:20 UTC: errata checked through `collatz_get_note` for n-fdede548a3 only (none). The
statement was not changed after the intake. Findings posted as n-fcb81e8661.

## 3. Independent finite check

`check.py` (stdlib, exact integers; `python3 -I check.py 191`, about a minute under PyPy 3.11), output
`out_check.txt`. Written from the statements; no code of the authors was run. Bounds fixed before running
(the B runs were sized to fit a minute; one extra non-vacuity run B2 was added after the first run showed
zero meetings in the statement's own range, which is said in the note).

- A. Tower identities T^(h+4)(9B-1) = V = T^(h+6)n and n >= 2^(h+J+9) on 300 random grid inputs; exit form
  T^j(2^b w + u) = 2^(b-j) 3^(t_j) w + T^j u and |T^j u| + 1 <= (3/2)^(t_j)(|u|+1) on 975,325 triples. PASS.
- B. Constructed Live inputs (random weight-s parity words of V lifted to grid w, Live tested exactly), all
  donors 0 <= b <= h-19, |u| <= U, first meeting of the two orbits in the full rectangle:
  h=21 U=2000 (40 inputs, 480,120 pairs), h=24 U=600 (60; 432,360), h=30 U=150 (30; 108,360),
  h=40 U=40 (12; 21,384): 0 meetings of any kind. B2 with b <= h-1 (d >= 3): 734,400 pairs, 42 meetings,
  all equal-clock ties with v = -1, none early, none with 0 < l - i' <= h/2.
- C. Sep(h, 4h, window) by integer powers, 2 <= h <= 6000: fails only for h <= 8 (20L, 100L), h <= 9 (200L),
  h <= 14 (400L). Early-window near-coincidence at U = h^8 with any M in [4h, 5h]: none.
- D. (C1)-(C3) as exact rational inequalities at J = 4h, 21 <= h < 3000: hold throughout at U = h, h^2,
  2^(h/16); last failure h = 95 at U = h^8, h = 1611 at U = h^64. W - max(1, 2.41A) L <= -12 on a sample of h
  up to 2*10^5 for A = 1, 2, 4, 8.

What the finite check does not do: it does not test the layer estimates, the injection or large h; the
statement's own range produced no meeting at these sizes, so section B is a check of absence only.

## 4. Negative controls

- Broken input (hypothesis |u| <= U dropped): w = 38162170516070916389043342222290 (h = 24, J = 96), b = 3,
  u = 2^9 V - 2^3 w meets V at clocks (i', l) = (0, 6): not early, not a tie, l - i' <= h/2. The classifier
  rejects it. PASS (the check has teeth).
- A grid point far below 243*2^J (w = 1727) gave no meeting in the rectangle: not a usable control, dropped.
- docs/CONTROLS.md: row 1 (world transfer) and row 16 (reflection): the deterministic part transfers; as an
  obstruction to one mechanism it claims no arrival statement, so these rows forbid nothing (don't apply as
  refutations). Row 12 (offset uniformity): no uniformity is assumed, the statement is per pair. Row 9
  (point -1): the form v = -1 is counted separately in n-5f1feab349. `./p controls run` has no input kind for
  a meeting-exclusion statement: NOT RUN mechanically.

## 5. Verdicts

- Statement matches source (hypotheses, quantifiers, scope): PASS. (R_U) as in n-5f1feab349 section 1; the
  rectangle, grid and Live are those of n-cd1e2e69aa.
- Lean kernel check: N/A (no Lean under review; the general-window two-width step is paper only, the landed
  TwoWidthSeparation covers the original windows).
- Replay of their certificate or computation: N/A (the notes carry no certificate; their code was not run).
- Finite checks: PASS within the bounds of block 3.
- Author response: NOT RUN (posted as n-fcb81e8661; no reply at close).

Obligations: O1 PASS (three margins, explicit (C1)-(C3)). O2 PASS (cutoff and W <= max(1, 2.41A) L). O3 PASS
(window max(W, D_0+7); two windows C_A L apart by 5 C_A L, spacing argument unchanged). O4 PASS (far and
pre-exit q-bounds use no bound on u). O5: the original i >= l line of n-134ebe6494 does follow from its
displayed bound ((3/2)^(b+l) 2^(i-l) = (3/2)^b 2^i (3/4)^l); the audit's repair is valid but was not needed.
O6 PASS.

Result against the prediction: as expected (0.8): (R_U) holds at U = h^A; C_A = max(20, ceil(2.41A)), D_0 = 10L.
Coverage label for the three notes' reduction at this scope: direct.
Not rechecked: nonlive share, hypergeometric regularity, first-tie injection (layer estimates).
