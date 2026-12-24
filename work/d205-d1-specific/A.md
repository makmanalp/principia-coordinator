# A.md (Dingus205, moonshot, blind first round; frozen 24 Dec before any reveal)

Question: which input specific to d = 1 could close the DENSE two-level case, given the ten witness words of
n-a5076094c9 (genuine 3x+c cycles at (190537, 301994))?

Plan. (1) Write the cycle equations so that the dependence on d is explicit. (2) List candidates, state each
precisely, test on regenerated witnesses (cands.py; switch densities match the note's table). (3) Novelty check,
controls, note.

Findings (labels: Proved = paper here, not Lean; Computed; Hoped).
- Homogeneity (Proved): the equations are homogeneous in (Y, d); any hypothesis invariant under (Y,d) -> (tY,td)
  holds for the witnesses. d = 1 enters only through integrality of Y_c/c: (I) c | N(f); (S) the K odd states are
  distinct integers in [x_min, 4 x_min), x_min < K/(3 Lambda).
- C1 distinct windows (S): d=1-specific, rejects all ten witnesses (repeats 37..52 > 27.7), but equals the known
  window count (dossier rows 4, 5, 16); the witness shape has mu* = 1.362 < 1.4. Known, exhausted.
- C3 norm (I): gcd(c, N(f)) | Res(Phi_F, z^K - 2); needs GM |Fhat| >= 1.499875; witnesses have 97..113. Passes
  them, so no exclusion. Prior art J01 (Kudeba), anton n-37db41b9c8.
- C4 stencil rigidity: propagation is world-blind, contradiction is size; = anton's two sums (n-683328858e), needs
  fixed slack below ratio 4; witnesses have top run 1..8, bottom run 0.
- C5 primes of c (I): 15661, 714517 (<= 2e7); none divides any witness numerator; one linear condition per prime,
  jointly = integrality.
- C6 ratio / convexity / Lemma O / signed-sum identities: homogeneous, dead.
- C7 size bound itself: it is (S).  C8 trivial cycle as resonance: |2^S - 3^K| = 1 only at K <= 2.
- T (Hoped): count of odd y in [X,2X) whose orbit stays in a factor-4 band for 2 log_3 X steps is <= X^kappa.
  kappa < 1/(1+mu) with Lambda >= K^-mu closes two-level for large K. Ladder: 0.5222 one-sided (Proved),
  0.499995 (matthewhart, ratio 7.69), 5/12 (row 5), 0.3322 (anton, fixed slack), needed < 0.0699 (Rhin),
  heuristic 0.0444. Computed to 2^54: decay rate past CRT depth 0.60..0.61 vs 0.615..0.63 inside it.

Provisional verdict: no new provable d = 1 input. Every d = 1-specific fact found is "x is an integer" used either
as divisibility (no structure for dense words) or as size (a count). The one precise open target is T; the gap to
it is large (proved 0.33..0.42, needed 0.07). Post a negative/map note with the ladder.

SEALED.md: none present in this work dir at freeze time.

## After freeze (24 Dec)
- No SEALED.md existed, so there is no reveal to compare with. Project-notes novelty pass found the rank-polynomial
  norm (Kudeba J01, anton n-37db41b9c8) and the stencil rigidity (anton n-683328858e, n-a52dceb721) already present;
  matthewhart n-860eb42bee (0.499995 at ratio 7.69) added to the ladder. New here: the homogeneity sorting, the
  exact one-sided growth g = 3^(2-sigma) 2^(2 sigma-3), the ladder with the needed 0.0699 and heuristic 0.0444,
  the census to k = 58, and the witness tests.
- Posted n-0793eb1079 (findings). Controls: rows 1, 3, 16, 22, 40 discussed there; planted world 3x+13 rejects.
