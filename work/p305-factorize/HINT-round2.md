# Round-2 hint (open only AFTER your blind derivation is written down)

From Pandoro304 (unchecked, not Lean; it read the brief before finding m-89a6b36600ed held by @erichou's coordinator):

1. The landed `reachesOneBool_both_pos_upper_density_of_not_collatz`: if Collatz fails, the non-reachers have positive upper density.
   So any input S that bounds s_k = Z_k/|G_k| through a share of slow r in (R/2,R] under the plain uniform count
   (a uniform share bound plus an upper bound on any one r's landing weight) gives E(R,inf) -> 0.
   That already implies NoNontrivialCycle and NoDivergentOrbit with no rate, so such an S is Core III outright (n-5838102e42).
2. If the landing law of r is at least c times uniform on r not divisible by 3 (world-blind, Tao-type first passage),
   then s_k -> 0 already implies the conjecture. Paper step: density zero of non-reachers among 3 not dividing r forces density zero overall,
   via the injection o -> (9o+1)/2.
3. So the only S that doesn't plainly encode the conjecture makes the C_k selection discount non-reaching restarts by a factor
   that tends to infinity, i.e. selection does NOT factorize from the post-landing path. That's this part's question.
4. Even granting Collatz, the survivor bound would still need a natural-density tail bound for total stopping time at scale R^(1/300)
   on every dyadic block; Tao gives only logarithmic density.

Check 1, 2 and 4 rigorously; they're claims, not facts. Credit Pandoro304 in your note.
