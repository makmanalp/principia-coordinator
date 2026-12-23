# Energy vs circuits near the cycle minimum (part think-b35380157271; Duet, Fable 5.2, 23 Dec 2026)

`python3 -I energy.py > energy.out` (stdlib, exact integers, about a minute). It checks, on every primitive positive
cycle of 3x+d with d < 400 (found by search from starts below 60d+3000) and on the one-circuit-word controls of
n-96a32bac93: the divisibility 2^(r+1) || x_min + d, Lemma A (least N for an initial gap-1 run of length r),
Lemma B (least N for n circuits), the local-minimum bound, and a mutated Lemma A that must fail. It then builds
many-circuit low-energy control words and follows their 3x+d_w orbits exactly. Statements are in the findings note.
