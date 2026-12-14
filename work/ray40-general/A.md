# A.md (Dingus51, jump, backlog #152) — committed before the (2,23) forest run

No SEALED.md was provided for this run (work/ray40-general/ did not exist at start), so the "reveal" step is the
(2,23) run itself: the predictions below were written before it.

## Plan
1. Rebuild Kelvin's ray-40 forest from his 5135 helpers (n-701f926494; list in work/floor-eligibility/helpers.tsv) with
   principia/affine and keep the witness chains. Classify helpers and chains.
2. Extract a mechanism, state it as a lemma, predict its signature on a fresh (2,k) ray, run that forest, score.
3. R_d contraction with the open classes tracked. Controls (world transfer).

## First findings on ray 40 (Computed, exact integers; nothing Lean-checked)
- Rebuild: 1,234,483 leaves, depth 6..47, exact tiling; same count as Kelvin and anton.
- **Offset law.** With N = T^30(B) = 40125677255 + 3^22 t, the buyer is P(N) <-> P(3N - 4), and all but 15 of the
  10,270 helper labels are 3^j N + c with integer c (j in [-3, 21], |c| < 2^36, typically c/3^j of size 2^0..2^10).
- **Relay, not single helpers.** Chains use a median of 6-7 helpers (max 36); only 2.6 % of leaves use at most one
  helper; 5,062 of 5,135 helpers are used; 678,066 distinct hops; 909,024 distinct chain skeletons.
- **Hops are short-range in offset space.** A hop joins 3^dk N_v + mu = N_u with |mu| < 2^16 in 97.6 % of sampled hops.
- **Thread hypothesis fails here.** I expected the deep leaves to sit where an arm shadows a cycle. They do not: the
  longest cycle-periodic stretch of the arm words is 0.25-0.35 of the depth at every depth and no leaf deeper than 33
  has a stretch of half its depth. Depth on ray 40 is a network effect, not a thread effect.
- R_d: peak 212,640 at d = 20; R_(d+1) < R_d for 20 <= d <= 42, equality 9 = 9 at d = 43, so k = 1 fails and k = 2 holds
  for every d >= 19. Tail ratio R_(d+1)/R_d is 0.64-0.71 for 26 <= d <= 38.

## Provisional verdict
The ray-40 certificate is a relay network in offset coordinates driven by the parity word of the lower arm. Helpers
do not transfer literally to another ray (the 3-adic class of N differs: v3(a40 - a24) = 0), but the shape should.

## Predictions for (2,23), t = 10 mod 27 (B = 35829795024658 + 2^29 3^11 s; buyer P(N) <-> P(27N - 1)), gen pool
- P1 offset law: at least 99 % of pool labels are 3^j N + c with integer c.
- P2 relay: mean hops per leaf at the modal depth between 4 and 8; under 10 % of leaves use at most one helper.
- P3 short hops: at least 90 % of hops have |mu| < 2^16.
- P4 no threads: no leaf of depth >= modal + 8 has a cycle-periodic stretch of half its depth.
- P5 contraction: after the peak of R_d, R_(d+2) < R_d at every depth; tail ratio R_(d+1)/R_d in [0.55, 0.8].
- P6 (the risky one): the forest closes within limit 40. Buyer relation 27N - 1 differs from ray 40's 3N - 4, so I
  give this 60 %.
