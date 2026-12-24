# d190-convergent: A.md (Dingus190, part m-49ebdca5cb24, jump) — committed before reading SEALED.md

Plan. (1) Redo the Legendre step with exact constants. (2) Ask what one lap of the level word can see
of a_(n+1). (3) Decide by exact integers: admissible two-level words at exceptional shapes, full
certificates; meet-in-the-middle enumeration of small-d two-level cycles at K <= 53.

First findings (labels: P = proved on paper, C = computed exactly, H = hoped; nothing is Lean-checked).
- P  Lemma L: |Lambda| = ln2/(zeta_(n+1) q_n + q_(n-1)) at a convergent, so Lambda < K^(-7/5) gives
     a_(n+1) > ln2 K^(2/5) - 2 for K >= 15 (Legendre needs K Lambda < ln2/2). Lambda > 0 forces an
     odd-index convergent. gcd(S,K) = g: the reduced fraction is the convergent.
- C  (665,1054) is on the wrong side (Lambda < 0). Certified CF (20529 terms, cf.py): no odd-index
     convergent with 41 <= K <= 10^10507 has K^(7/5) Lambda < 1; minimum 1.59 at K = 190537 (a_14 = 55).
- P  The period-q_(n-1) structure of one lap of the clock word is governed by a_n; a_(n+1) enters one
     lap only through the size of Lambda.
- P+C Rank-step identity 2^v Y(n+1) = 3^u Y(n) + d G(n), u S = 1 + v K; hence
     E(n) = (theta-1) D(n) + d (theta/3) 2^(n/K) beta(n); convexity holds when beta(n) > -beta*,
     beta* ~ zeta_(n+1)/2. A large a_(n+1) relaxes convexity.
- P+C Band family (family.py): >= 2^floor((K-1)/6) admissible words with |W| <= B; all convex when
     6.01 B < beta*. Exact certificates at (190537,301994): D > 0, E > 0 at every rank, switch
     density 0.45-0.46, P(15) about 0.87 K against the target 11207.
- C  MITM (mitm.py): switch density of small-d two-level cycles = that of uniform admissible words,
     at convergent and non-convergent shapes alike; residues of N(f) look equidistributed.

Provisional verdict. The exceptional-convergent condition forces nothing on the level word beyond
what the shape already gives: an exact witness family (cycles of 3x+c, c = 2^S - 3^K) is admissible,
positive, monotone, convex, switch-dense and of near-full window complexity. The missing d = 1 input
is integrality together with the size bound D_0 <= T (c | N(f)); the convergent makes that congruence
easier by the factor a_(n+1), not harder. Confidence 0.85 that no hidden word-level consequence of
the convergent survives (the open door: an argument that uses d = 1 through D_0 <= T and a_(n+1) jointly).

Sealed list: no work/d190-convergent/SEALED.md existed at reveal time, so there is nothing to compare.
