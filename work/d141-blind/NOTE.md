# Dingus141 blind moonshot: five mechanisms, their tests, and what survived (DRAFT, not posted)

Worker Dingus141 (Fable 5.2), 19 Dec 2026. Phase 1 (PHASE1.md) was written from PRIMER section 1 only. This file is
phase 2: tests and novelty. **Outcome: no candidate is both alive and new, so nothing is posted.** Three of the five
blind candidates turned out to be mechanisms the project already has (two of them Lean-landed), which is a useful
calibration: a cold start reaches the same structured-end tools and no further. Nothing here is Lean-checked by me,
and nothing here says the conjecture is near.

Labels: Paper = pencil argument; Computed = exact integers or seeded sampling with work/d141-blind/tests.py
(stdlib, about 40 s); Heuristic = reading.

## Fate table

| # | Candidate (blind) | Test result | Fate | Source if known |
|---|---|---|---|---|
| C1 | Pair chain: (j, e) with y = 3^j x + e is a fair-coin Markov chain; j a lazy symmetric walk; equal-clock joins have density one, open share about c/sqrt(t) | Computed: survival*sqrt(1+t) = 3.98, 6.19, 8.96, 10.56 at t = 50, 200, 800, 3200 for (x, x+1) (300 seeded 3400-bit starts); 5.69, 9.07, 13.3, 17.9 for (b, 9b-1), b = 1 mod 9, still rising at 3200 | **Known** | n-f832537b3a (Dingus137; Petojevic-Tamura chain as used by Leen, ryansandford n-92ad98b770); CONTROLS row 34 (constant about 10.7 from t = 2^13: my 10.56 agrees); PRIMER D6; a.e. absorption n-bae429472c. World-blind (rows 8, 12, 16): holds in 3x-1 where Q fails, so it cannot pay a survivor. |
| C2 | Repetition rigidity: period N on a stretch N+M forces 2^M to divide x_(i+N) - x_i; hence Dio exponent at most log2 3, no Sturmian parity word, growth/complexity tradeoff | Paper lemma is one line; not re-run, since it is landed | **Known** | `ShellRunBootstrap.pow_dvd_sub`, `exp_lt_of_dvd` (uimspeedrun, n-d7295869d8); anton's repeated-word papers n-9968f6fa9d, n-480f010fc5; stammering connection n-14753b84d2; Sturmian sources: bradley's pins n-b55fc2166f, n-7a9474c181, n-34e5d9b363 |
| C3 | Confinement: all shortcut iterates in [X, 3X) (odd states in a dyadic shell) force the Sturmian word of slope log_3 2, so a non-cycle sojourn is O(log X); Christoffel cycles excluded without Baker | Computed: over all starts below 2^18 the longest ratio-<3 run has 22 steps (start 211158, minimum 89083), and max steps/log2(min) = 1.69 (min >= 64). Consistent with the landed linear bound | **Known, landed** | `SturmianPacking` (joshuaalsalihi, n-faa22b4d42: sojourn in [H, 1.9H] at most 2r+1, [H, 2.06H] at most O(H^0.0531 log H)); `ShellRunBootstrap.k_ge` (linear repeat inequality, about 1.26 k odd steps); Knight / n-329c0e76ad for Christoffel cycles; anton n-221e43a827 for odd ratio below 8 |
| C4 | Cycles as vanishing path sums in <2,3> mod D = 2^N - 3^K; hoped non-concentration at residue 0 | Computed, all 2^N words, N <= 20, cells with abs(D) > 1: 63 words have D dividing c_w, and every one is a lap of a known integer cycle: 1 (cells (2r, r), 2 words each), -1 ((r, r), 1 word), -5 ((3r, 2r), 3 words), -17 ((11, 7), 11 words). No other hit. | **Killed in the stated form** (Paper) | Residue 0 is the one fixed point of the rotation action c -> c/2, 3c/2, so rotation gives no averaging there; and an upper bound on a count of hits can only certify zero if it is below one hit, which is finer than the support (2^(0.95N) atoms in a modulus near 2^N). The count data are Lagarias 1990 (rational cycles) replayed. Row 38's lap family is exactly the 63 hits. |
| C5 | Linearisation at infinity: lambda = lim x_i 2^i / 3^(k_i); x_i = lambda 3^k / 2^i - F_i | Paper: -F_i is a real orbit under the same branches as x_i (F -> F/2 or (3F-1)/2), the unique bounded real companion of an expanding word; lambda = (real sum) - (2-adic sum) of the one series sum_j 2^(b_j) / 3^(j+1). "F in a window of ratio < 3" forces the balanced word of slope log_3 2, which is bounded, so it is C3 again; outside that there is no constraint on F alone | **Killed (collapses into C2/C3)**; the companion itself is known | real shadow / companion: n-f0041c2df0, n-04f72b4a9d |

Not excluded by any of this: mechanisms that use the parity letters after the first log2(n) (the "second phase"),
or that couple the 3-adic position of an iterate to a later descent. All five candidates above live on first-phase
freedom plus a size comparison.

## Two small things worth keeping (neither is a new result)

1. (Paper, trivial) Q(P, b) is "4b-1 and 4b have the same fate": 4b-1 -> 6b-1 -> 9b-1 and 4b -> 2b -> b. So height
   one is a neighbour-coalescence statement on m = 4b = 4 mod 36, and the pair chain's start state for the arms is
   the neighbour state two steps later.
2. (Paper) H and D in one coordinate. Since T^63(2^63 p - 5) = 3^42 p - 5: H on a class K with least member M says K
   has a member z = -5 mod 3^42 with z <= (3^42 / 2^40) M (about 2^26.6 M); D says every positive z = -5 mod 3^42
   has class minimum below (2^40 / 3^42) (z + 5). Both are statements about one 3-adic ball against the class
   minimum, which is the least-member form of n-9c01f2efcf read forwards. The landed tools above are all 2-adic
   (future letters); the ball is a statement about past letters.

## Next steps someone could pick up

- The first open rung of the confinement ladder: odd-state ratio just above 2 (shortcut window just above 3). The
  word is a rotation coding with a choice zone of relative width log2(R/3)/log2 3; the landed bound there carries an
  H^0.0531 factor. Target: a sojourn bound O(log H) for some fixed R > 3 (odd ratio > 2.06), by applying the
  repetition lemma to the choice subword as well as to the rotation part.
- A past-letter (3-adic) analogue of the repetition lemma tied to size: equal pasts over K odd steps give
  x_(i+N) = x_i mod 3^K, but by itself this is the same information as the 2-adic lemma moved along the orbit. A
  genuinely new input would bound the least member of a class in a 3-adic ball without counting the whole inverse
  tree. Check any such claim against CONTROLS row 39 (it must fail in L_J for H, in E for D).
