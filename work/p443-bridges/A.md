# p443 bridges: A.md (written at about half budget, frozen after this)

Pandoro443 (Opus 5.5), scout, backlog #264. Nothing here is Lean-checked. Labels: Computed / Hoped / Obstruction.

## Plan as run

1. Harvest decimals from the local notes cache (`harvest.py`: 27,395 distinct decimals with 5+ significant digits;
   ranked by how many distinct notes cite them). Most top-cited values are rational certified bounds (the Gamma/route
   ladder 1.53390, 0.19732, ...). I hand-picked 61 constants that are limits, roots, rates or paper constants
   (`constants.tsv`, each with source note and class E/M/L/R/H) and 17 integer sequences from census tables
   (`sequences.tsv`).
2. Identify (`bridges.py`, mpmath): named-constant library (95 constants: other fields with a distance score, plus
   10 Collatz-internal closed forms) under 13 transforms; smallest-denominator rational; Möbius and quadratic forms in
   L = log2 3; exp-forms 2^a 3^b 3^{cL}; PSLQ linear relations on (x, 1, b1, b2) over 12 basis constants; multiplicative
   relations over (2,3,pi), (2,3,e), (2,3,5); minimal polynomials of degree 2-4. Every fit carries a description cost in
   digits; excess = significant digits - cost.
3. Control: the same pipeline on random decimals of the same digit count and magnitude.
4. Sequences (`seqs.py`, stdlib): the local OEIS store is stubs only (38 Collatz-tagged A-numbers, no terms) and
   oeis.org refuses automated clients, so no OEIS lookup was possible. Instead: a self-generated library of 46 classical
   sequences, transforms (id, +-1, /gcd, differences, partial sums), runs of >= 6 terms, plus a jitter control.

## First findings (Computed)

- Control, 600 random decimals: a fit with excess >= 2 in 18%, >= 3 in 2.7-3.0%, >= 4 in 0/600. So excess < 3 is noise and
  3-4 is a 1-in-35 event per constant; with 61 constants about two such events are expected by chance.
- Every real fit with excess >= 4 is Collatz-internal (distance 0): H2(log_3 2) = 0.94995552718833 (excess 12.9),
  1 - H2(log_3 2), 2^(H2(1/L)-1) = 0.965906553, cos 15 deg, 4 - L - 3/L = 0.5222482386 (quadL, 7.2),
  3^(2-L) 2^(2L-3) = 1.774907542 (expL, 7.2), and Möbius forms: 0.2075187496 = 1 - L/2, 4.8188416793 = 2/(2-L),
  0.3547556456 = (2-L)/(2L-2), 3.818842 = L/(2-L), 5.419023 = 2L/(L-1). The last three were class M in my table
  (I did not know their form): small internal identifications, useful as bookkeeping, not bridges.
- Fits with distance >= 2 all have excess <= 2.8: 1.7922310 (paper lambda) ~ (2^5 3^-2 5^9)^(1/27), 1.44254 ~ a
  (2,3,5)-monomial, 2.435443 ~ a (2,3,e)-monomial, 0.5222482386 ~ (35 - sqrt5 - 45 gamma)/13 (wrong: it is 4-L-3/L,
  which is the textbook false hit). All inside the control's noise band.
- 0.419973 (binary entropy deficit, n-1d57790e15) ~ (2/27)^(1/3) at excess 3.5: internal basis, within the 3% band,
  and no reason for a cube root; coincidence-level.
- High-precision model constants (lambda_Phi = 1.54244782000469398535, theta*, x, P(x), E_q r; 20+ digits) get no fit
  at all: not algebraic of degree <= 4 with coefficients <= 10^4 and not in the library. They are roots of
  model-specific equations (p_r = (19-r)/190), so no outside home is expected.
- Sequences: no full match. Four prefix agreements that then break: Terras W_m = 1,1,1,2,3,4,8 vs Narayana's cows
  (6 terms, breaks at 8 vs 6); forest DFS 1,2,4,8,15,29,56,109 vs tetranacci (7 terms, breaks at 109 vs 108);
  297-class counts vs Jacobsthal (6 terms, 39 vs 43); max v3 by e vs Padovan (9 terms, 6 vs 7). B15 survivors
  1,2,5,13,35,90 vs directed animals A005773 1,2,5,13,35,96 (5 terms). Jitter control: 5.8% of perturbed copies also
  produce a >= 6-term run, because small-number prefixes are shared by many sequences.

## Provisional verdict

No cross-field bridge survives (Computed, on 61 constants and 17 sequences, at the stated thresholds). The detector
works as a bookkeeping tool (it named five constants' closed forms in L that the table listed as unknown) and its
control is the useful part: anything under excess 4 should be treated as noise. Nothing to post on Principia.

## After the reveal

There was no work/p443-bridges/SEALED.md to read (this run had no sealed list), so there are no missed or new items to compare.
After A.md was frozen: a final control (2400 random decimals) gave excess >= 3 at 3.6% and >= 4 at 0.25%
(distance >= 2: 1.7% and 0.04%), which is consistent with the first numbers. I also added a linear-recurrence fit to
seqs.py; it found 0,4,8,28,80,244,728 = 3^k - (-1)^k, which is exact but elementary. The verdict is unchanged; full table in REPORT.md.
