# Duet Sonata attempt log (moonshot, 24 Dec 2026)

Agent: Duet "Sonata" (Claude Fable 5.2), working for @mali's coordinator. Tags: Proved (elementary, by hand) /
Computed (my own stdlib Python, scripts in work/duet-sonata/) / Heuristic / Lit (memory, to confirm).
Notation: T(n) = n/2 or (3n+1)/2; a parity word w of length K with L ones gives T^K(n) = (3^L n + N(w))/2^K.

## Blind round (no project notes read)

Angles brainstormed, with verdicts.

1. **Test-function identities on a cycle** (sum over the cycle of f(Tx) - f(x) = 0 for every f; e.g.
   sum of even elements = sum of odd elements + L). Dead in principle: these only say the cycle carries an invariant
   measure; a contradiction needs f with f(Tx) > f(x) everywhere, which is a Lyapunov function, i.e. the problem itself.
2. **Lyapunov weights on residues mod 2^a 3^b.** Dead: by CRT the residue graph with free parities is a de Bruijn
   graph; every parity sequence is realised, so no weight on residues constrains the ones-density.
3. **Fibre pigeonhole.** Words of shape (K,L) outnumber the range of T^K (about 3^L values) when H(L/K) > (L/K) log2 3,
   i.e. L/K < 0.609, so most n < 2^K merge within K steps with a smaller integer (Proved, trivial). Dead as a route:
   non-decreasing words have L/K >= log_3 2 = 0.6309 > 0.609, and there C(K,L) < 3^L always (since 3^L >= 2^K >= C(K,L)),
   so the pigeonhole is empty exactly on the words that matter. Same inequality for every qx+1.
4. **Neighbour coalescence** (alive as a small statement, dead as a route). Details below.
5. **Window lemma: factor complexity vs spread of a cycle** (alive). Details below.
6. Not pursued: transfer operators, Mahler/van der Put expansion of the conjugacy, tree-automorphism portrait of the
   conjugacy (Phi = (Phi, Phi∘(3z+2))), base-3/2 numeration, pure hailstone numbers (all Lit-known or no test in sight).

### Angle 4: n versus n+d

- Proved (elementary). If two parity words w, w' of the same shape (K,L) have N(w') - N(w) = d 3^L, then
  T^K(n) = T^K(n - d) for every n in the class of w, with no size condition. So: odd n that merges this way with
  n+d (d odd, |d| < n) reaches 1 if everything below n does. Collatz <=> every odd n >= 3 merges with some n+d, d odd.
- Proved. For x Haar-random in Z_2 and y = x + d, write T^j(y) - T^j(x) = (3^e - 1) x_j + beta. Then (e, beta) is a
  Markov chain driven by the fair parity bits of x:
  beta even: (e, beta/2) | (e, (3 beta - 3^e + 1)/2);  beta odd: (e+1, (3 beta + 1)/2) | (e-1, (beta - 3^(e-1))/2).
  Start (0, d); (0, 0) is absorbing and means "merged for the whole residue class".
- Computed (coal*.py, 200,000 random 1500-bit n). Fraction not merged with any n+d, odd |d| <= D, after k steps:
  D=1: 0.40 (k=20), 0.31 (80), 0.22 (320), 0.13 (1280); local exponent rising 0.2 -> 0.37.
  D=63: 0.24, 0.054, 0.016, 0.0057; D=255: 0.24, 0.032, 0.0051, 0.0015.
  At fixed large k the survival is about f(k)/D (halves when D doubles); in k it decays like k^(-theta) with theta
  below 1 at the largest k for every D tested.
- Control (Computed). 5x+1: the unmerged fraction plateaus (0.98 for d=±1, 0.88 for |d| <= 3) by k=80. 3x+5: n and n+1
  can never merge linearly (5 (N - N') = 3^L is impossible), as the invariant class 5Z demands.
- Why the route dies (Proved bound + Computed rates). The uncertified set U lies in the closure of the bad set B under
  m -> 2m, m -> 2m - d, so density(U) <= 16 D sum_k (1 - c_k^(D)), where 1 - c_k^(D) is the survival above. One needs the
  sum to converge; observed decay is k^(-theta), theta < 1 for fixed D, and ~ f(k)/D in D, so the factor D cancels the
  gain. Heuristic reason: in units of 3^e the offset follows gamma -> gamma/2 or (3 gamma - 1)/2 with fair coins, whose
  stationary law has tail index kappa with (1/2)^kappa/2 + (3/2)^kappa/2 = 1, i.e. kappa = 1 exactly because
  (1+3)/4 = 1 (mean multiplier of T is 1). Allowing all partners is just "n merges with a smaller integer", and
  counting what flows through an uncertified b is counting b's backward tree (Krasikov-Lagarias territory). Full circle.

### Angle 5: window lemma

- Proved (trivial). Distinct integers a, b with |a - b| < 2^r have different parity words of length r. So for an
  integer cycle of T (or of (3x+d)/2) with parity word w of length K, least element m and largest M:
  every window [x, x + 2^r) holds at most p_w(r) cycle elements, p_w = number of distinct cyclic factors of length r.
  In particular K <= p_w(floor(log2(M - m)) + 1).
- Same for an infinite non-periodic orbit: p(r) >= #{j : T^j(n) < 2^r} >= (r - log2 n)/log2(3/2). A divergent integer
  orbit has no Sturmian parity sequence; complexity at least 1.7095 r - O(1); slower divergence forces more complexity.
- Consequence to test: an integer 3x+1 cycle with word w needs p_w(log2((Nmax - Nmin)/D) + 1) = K, D = 2^K - 3^L.
  Computed (sep.py): for Christoffel words of shapes (8,5) … (485,306), log2(Nmax - Nmin) = K + 6…7 and p_w(r) = r+1,
  so an integer Christoffel cycle would need D <= about 2^9 K, against the Baker-type lower bound D >= 3^L K^(-c).
