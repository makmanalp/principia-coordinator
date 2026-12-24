# The 17 census sequences against the local OEIS dump (Sorbet363, Sonnet 5.6, 24 Dec 2026)

Data: OEIS `stripped.gz` / `names.gz` of 24 Dec 2026, downloaded by hand into `work/data/oeis/` (gitignored, local only;
oeis.org was not contacted). OEIS content is CC BY-SA 4.0; sequences are cited by A-number. Everything here is
**Computed**; nothing is proved and nothing was posted.

## Verdict

**No candidate bridge.** Only two of the 17 sequences match an OEIS entry over all their terms:

| ours (source) | A-number | name | terms | transform | reading |
|---|---|---|---|---|---|
| W_m: 1,1,1,2,3,4,8,13,19,38,64,128,226 (n-9d52f2ff63) | A076227 | Number of surviving Collatz residues mod 2^n | 13/13 | id | Collatz: a citation, already cited by n-9d52f2ff63 |
| 0,4,8,28,80,244,728 (n-62a8be22eb) | A105723 | a(n) = 3^n - (-1)^n | 7/7 | id | outside Collatz, but elementary (the recurrence Pandoro443 had already fitted); not a bridge |
| same | A015518 | a(n) = 2a(n-1) + 3a(n-2) | 7/7 | /gcd (4) | the same closed form divided by 4 |
| same | A116408 | e.g.f. exp(x)(Bessel_I(2,2x) - Bessel_I(3,2x) + Bessel_I(4,2x)) | 7/7 | /gcd | diverges from A015518 later (546 vs 547); ours stops before |
| same | A144034 | eigentriangle rows | 6/6 | diff | the differences 4,4,20,52,164,484 inside a triangle built from 3-power sequences |

Everything else is a prefix that diverges, at rates the control shows are ordinary:

| ours (source) | best partial | name | terms | transform | Collatz? |
|---|---|---|---|---|---|
| W_m (n-9d52f2ff63) | A126042 | f(x^3)/(1 - x f(x^3)), f = ternary trees A001764 | 11/13 | id | no; 98 vs 128. Likely a nearby rational-slope path count (Hoped, not checked) |
| W_m | A219968 | 3 X n tilings by trominoes and squares | 9/13 | id | no |
| 1,2,5,13,35,90,225,611 (n-541578afc5, \|S_k\|) | A382574 | shallow permutations avoiding 123 | 7/8 | id | no; continues 525, ours 611 |
| 1,2,4,8,15,29,56,109,... (n-890f91be54) | A217282 | exp of a binomial-square series | 8/11 | +1 | no |
| same | A000078 / A066369 | tetranacci / subsets with no 4-term AP | 7/11 | id | no |
| 1,1,3,5,11,21,39,75,141 (replay_batch18) | A146787 / A147243 | symmetric binary arrays | 7/9 | id | no |
| 1,1,3,4,6,12,20,37,52,83 (n-03be0a205a) | A329671 | Motzkin excursions avoiding UU, HH, DD | 7/10 | id | no |
| 1,3,6,12,22,39,73,... (n-8c29536aa3) | several | (12 hits, none longer than 6) | 6/13 | id, +1 | no |
| 0,1,1,2,2,3,4,6,8,13,... (n-ad9e1b1ee7) | several | (e.g. A103632, A098492) | 9/13 | id, +1 | no |
| 1,3,8,14,18,25,29,35 (n-eddd465a5b) | several | digits of constants (on first differences) | 6/7 | diff, id | no; noise |
| 0,1,1,1,2,2,3,4,5,6,9,9,12,13 (n-f7eda063a5) | A008483 / A026796 | partitions into parts >= 3 | 11/14 | id | no; next term 10 vs 9 |

No hit of 6 or more terms: killed_k (n-541578afc5), 1,1,2,9,30,123,198 (n-434e7dde03), 1,3,7,16,32,... (n-8e641247a7),
the N_s^(2) table (n-7146c14902), Spitzer equality cases (n-a9df265f62), D(a,s) (n-cc6fee8f66), open-class counts
(n-defe09cdbd). That is 7 of 17.

## False-hit control

40 copies of each sequence with one random term changed by 2 to 15% (at least 1), same search (680 copies).

- Some run of >= 6 terms still matches: **354/680 (52%)**. This mostly reflects the untouched part of the sequence, and
  says that a 6-term run in a database of about 400,000 sequences is no evidence.
- A match as long as the original's best: **216/680 (32%)**.
- A match over **all** terms: **13/680 (1.9%)** (7 from n-eddd465a5b, whose first differences are small digits; 4 from
  n-62a8be22eb; 2 from replay_batch18). For W_m: 0/40.

So only full-length matches on long, varied sequences deserve attention, and the one among ours is the known
A076227.

## Limits

Contiguous matches only (no every-k-th-term, binomial or Euler transforms), only the terms printed in the dump
(about 260 characters per entry), and only the terms our notes print. Matching needs >= 4 distinct values in the run.

## Tool

`uv run python work/p443-bridges/seqs.py --oeis work/data/oeis "1,2,5,14,42,132" [--controls K] [--top N]`
(or pass a `.tsv` of `terms<TAB>source`; default `sequences.tsv`). One pass over the dump, about 5 s; typed, stdlib.

## Raw output (top 8 hits per sequence)

```
== 1,1,1,2,3,4,8,13,19,38,64,128,226  [n-9d52f2ff63]  13 terms; 1416 (transform, A) hits
  A076227  id    13/13 terms (ours from 0, theirs from 0)  Number of surviving Collatz residues mod 2^n.
  A126042  id    11/13 terms (ours from 0, theirs from 0)  Expansion of f(x^3)/(1-x*f(x^3)), where f(x) is the g.f. of A001764, whose n-th term is binomial(3n,n)/(2n+1).
  A219968  id    9/13 terms (ours from 0, theirs from 0)  Number of tilings of a 3 X n rectangle using straight (3 X 1) trominoes and 2 X 2 tiles.
  A018149  psum  8/13 terms (ours from 0, theirs from 0)  Powers of fifth root of 12 rounded up.
  A195774  diff  8/12 terms (ours from 0, theirs from 62)  Decimal expansion of arccot(6).
  A220691  -1    8/13 terms (ours from 0, theirs from 36)  Table A(i,j) read by antidiagonals in order A(1,1), A(1,2), A(2,1), A(1,3), A(2,2), A(3,1), ..., where A(i,j) is the number of ways in which we can ad
  A350437  -1    8/13 terms (ours from 1, theirs from 0)  a(n) is the number of integers that can be represented in a 7-segment display by using only n segments (version A006942).
  A005853  id    7/13 terms (ours from 0, theirs from 1)  The coding-theoretic function A(n,8,7).
== 1,2,5,13,35,90,225,611  [n-541578afc5]  8 terms; 2 (transform, A) hits
  A382574  id    7/8 terms (ours from 0, theirs from 1)  a(n) is the number of shallow permutations of length n that avoid 123.
  A349973  -1    6/8 terms (ours from 0, theirs from 0)  a(n) = Sum_{k=0..n} k*A349976(n, k).
== 1,1,2,4,15,45,64,242  [n-541578afc5]  8 terms; 0 (transform, A) hits
== 1,2,4,8,15,29,56,109,214,421,828  [n-890f91be54]  11 terms; 52 (transform, A) hits
  A217282  +1    8/11 terms (ours from 0, theirs from 2)  G.f.: A(x) = exp( Sum_{n>=1} x^n/n * Sum_{k=0..n} binomial(n,k)^2 * x^k*(1-x)^k ).
  A000078  id    7/11 terms (ours from 0, theirs from 4)  Tetranacci numbers: a(n) = a(n-1) + a(n-2) + a(n-3) + a(n-4) for n >= 4 with a(0) = a(1) = a(2) = 0 and a(3) = 1.
  A047061  +1    7/11 terms (ours from 0, theirs from 1)  a(n) = Sum_{i=0..n} A047060(i,n-i).
  A066369  id    7/11 terms (ours from 0, theirs from 0)  Number of subsets of {1, ..., n} with no four terms in arithmetic progression.
  A089074  -1    7/11 terms (ours from 0, theirs from 0)  Expansion of x*(1 + x + x^2)/(1 - 2*x + x^5).
  A108564  id    7/11 terms (ours from 0, theirs from 2)  a(0) = 0, a(1) = 1, a(2) = 1, a(3) = 2, a(4) = 4, for n>3: a(n+1) = SORT[a(n) + a(n-1) + a(n-2) + a(n-3)], where SORT places digits in ascending order
  A190822  diff  7/10 terms (ours from 0, theirs from 1)  G.f. satisfies: A(x) = Product_{n>=1} (1 + x^n) * (1 + x^(2n)*A(x)).
  A239555  id    7/11 terms (ours from 0, theirs from 2)  Number of compositions of n such that the first part is 1 and the second differences of the parts are in {-5,...,5}.
== 1,1,2,9,30,123,198  [n-434e7dde03]  7 terms; 0 (transform, A) hits
== 1,3,7,16,32,69,140,287,584  [n-8e641247a7]  9 terms; 0 (transform, A) hits
== 1,1,3,5,11,21,39,75,141  [replay_batch18]  9 terms; 40 (transform, A) hits
  A146787  id    7/9 terms (ours from 0, theirs from 4)  Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 0100-1100-1111 pattern in any orientati
  A147243  id    7/9 terms (ours from 0, theirs from 4)  Number of n X n binary arrays symmetric about both diagonal and antidiagonal with all ones connected only in a 1101-0111-0010 pattern in any orientati
  A000975  psum  6/9 terms (ours from 0, theirs from 1)  a(2n) = 2*a(2n-1), a(2n+1) = 2*a(2n)+1 (also a(n) is the n-th number without consecutive equal binary digits).
  A001045  id    6/9 terms (ours from 0, theirs from 1)  Jacobsthal sequence (or Jacobsthal numbers): a(n) = a(n-1) + 2*a(n-2), with a(0) = 0, a(1) = 1; also a(n) = nearest integer to 2^n/3.
  A007873  id    6/9 terms (ours from 0, theirs from 0)  Indices of last windows of trapezoidal maps.
  A052953  +1    6/9 terms (ours from 0, theirs from 0)  Expansion of 2*(1-x-x^2)/((1-x)*(1+x)*(1-2*x)).
  A094536  -1    6/9 terms (ours from 0, theirs from 0)  Number of binary words of length n that are not "bifix-free".
  A116385  psum  6/9 terms (ours from 0, theirs from 2)  Expansion of e.g.f. Bessel_I(2,2x) + 2*Bessel_I(3,2x) + Bessel_I(4,2x).
== 1,1,3,4,6,12,20,37,52,83  [n-03be0a205a]  10 terms; 8 (transform, A) hits
  A329671  id    7/10 terms (ours from 0, theirs from 1)  Number of excursions of length n with Motzkin-steps avoiding the consecutive steps UU, HH and DD.
  A024405  +1    6/10 terms (ours from 0, theirs from 3)  Number of products of distinct primes <= p(n) equal to 1 (mod p(n)).
  A095016  id    6/10 terms (ours from 0, theirs from 1)  Number of 6k+5 primes (A007528) in range [2^n,2^(n+1)].
  A095765  id    6/10 terms (ours from 0, theirs from 1)  Number of primes in range [2^n+1, 2^(n+1)] whose binary expansion begins '10' (A080165).
  A124571  id    6/10 terms (ours from 0, theirs from 1)  Expansion of limit b(n)/x^n where b(n) = b(n-1)^2 + b(n-1)*x, b(1) = x^2.
  A274355  psum  6/10 terms (ours from 0, theirs from 1)  Convolution of A048272 and A022567.
  A290409  diff  6/9 terms (ours from 0, theirs from 24)  Decimal expansion of the real part of the solution of z = (i+z)^i in C (i is the imaginary unit).
  A332279  id    6/10 terms (ours from 0, theirs from 1)  Number of widely totally normal compositions of n.
== 1,3,6,12,22,39,73,133,249,474,906,1736,3358  [n-8c29536aa3]  13 terms; 12 (transform, A) hits
  A051013  +1    6/13 terms (ours from 0, theirs from 1)  Number of nonaveraging subsets on {1,2,...,n}.
  A066982  id    6/13 terms (ours from 0, theirs from 1)  a(n) = Lucas(n+1) - (n+1).
  A114832  +1    6/13 terms (ours from 0, theirs from 1)  Each term is previous term plus ceiling of harmonic mean of two previous terms.
  A128609  +1    6/13 terms (ours from 0, theirs from 2)  a(1)=a(2)=1; a(n) = a(n-2) + a(n-1) + (number of terms from among {a(1), a(2), ..., a(n-1)} which are prime).
  A168043  +1    6/13 terms (ours from 0, theirs from 1)  Let S(1)={1} and, for n>1 let S(n) be the smallest set containing x+1, x+2, and 2*x for each element x in S(n-1). a(n) is the number of elements in S(
  A239553  +1    6/13 terms (ours from 0, theirs from 3)  Number of compositions of n such that the first part is 1 and the second differences of the parts are in {-3,...,3}.
  A246597  id    6/13 terms (ours from 0, theirs from 0)  A070952(2^n-1).
  A335471  +1    6/13 terms (ours from 0, theirs from 2)  Number of compositions of n avoiding the pattern (1,2,1).
== 0,1,1,2,2,3,4,6,8,13,20,30,44  [n-ad9e1b1ee7]  13 terms; 3401 (transform, A) hits
  A006207  id    9/13 terms (ours from 0, theirs from 2)  Generalized Fibonacci numbers A_{n,2}.
  A098492  id    9/13 terms (ours from 0, theirs from 0)  Number of partitions of n with parts occurring at most thrice and an odd number of parts. Row sums of A098490.
  A103632  id    9/13 terms (ours from 0, theirs from 1)  Expansion of (1 - x + x^2)/(1 - x - x^4).
  A114541  id    9/13 terms (ours from 0, theirs from 1)  Number of correct decimal digits given by the n-th convergent to the Euler-Mascheroni constant.
  A127207  +1    9/13 terms (ours from 0, theirs from 0)  Half-indexed Lucas numbers a(n)=round(sqrt((1+sqrt(5))/2)^n) a(2n)=L(n)=A000032, so a(n)=L(n/2).
  A147663  +1    9/13 terms (ours from 0, theirs from 1)  Expansion of 1/(1 - x - x^2 + x^3 - x^7 + x^9 - x^11).
  A173513  +1    9/13 terms (ours from 0, theirs from 1)  a(n) = ceiling(A173510(n)/2).
  A367693  +1    9/13 terms (ours from 0, theirs from 7)  G.f. A(x) satisfies A(x) = 1 / ((1 + x) * (1 - x * A(x^3))).
== 0,4,8,28,80,244,728  [n-62a8be22eb]  7 terms; 5 (transform, A) hits
  A015518  /gcd  7/7 terms (ours from 0, theirs from 0)  a(n) = 2*a(n-1) + 3*a(n-2), with a(0)=0, a(1)=1.
  A105723  id    7/7 terms (ours from 0, theirs from 0)  a(n) = 3^n - (-1)^n.
  A116408  /gcd  7/7 terms (ours from 0, theirs from 1)  E.g.f. exp(x)*(Bessel_I(2,2*x) - Bessel_I(3,2*x) + Bessel_I(4,2*x)).
  A111017  /gcd  6/7 terms (ours from 0, theirs from 0)  a(n) = (A102877(n+1) - A102877(n))/2.
  A144034  diff  6/6 terms (ours from 0, theirs from 21)  Eigentriangle read by rows, T(n,k) = A123932(n-k)*A046717(k-1), 1 <= k <= n.
== 1,3,5,15,35,68,132  [n-7146c14902]  7 terms; 0 (transform, A) hits
== 1,2,5,8,27,46,65,149  [n-a9df265f62]  8 terms; 0 (transform, A) hits
== 221,707,2651,8483,17231,56597,214061,686453  [n-cc6fee8f66]  8 terms; 0 (transform, A) hits
== 1,3,8,14,18,25,29,35  [n-eddd465a5b]  8 terms; 6 (transform, A) hits
  A197687  diff  6/7 terms (ours from 0, theirs from 89)  Decimal expansion of 3*Pi/(6 + 2*Pi).
  A332091  diff  6/7 terms (ours from 0, theirs from 95)  Decimal expansion of the arithmetic-geometric mean AGM(1, 1, 2) defined as limit of the sequence x(n+1) = P(x(n)) with x(0) = (1, 1, 2) and P(a,b,c) =
  A187201  diff  6/7 terms (ours from 1, theirs from 42)  Parse Gijswijt's sequence A090822 into distinct phrases 1, 12, 11, 2, 22, 3, 112, 1122, 23, ...; a(n) = length of n-th phrase.
  A256155  diff  6/7 terms (ours from 1, theirs from 71)  Decimal expansion of a constant related to A074141.
  A352218  diff  6/7 terms (ours from 1, theirs from 50)  a(n) = least k such that A003592(n) | 20^k.
  A312569  id    6/8 terms (ours from 2, theirs from 2)  Coordination sequence Gal.6.531.1 where Gal.u.t.v denotes the coordination sequence for a vertex of type v in tiling number t in the Galebach list of 
== 41,51,62,86,107,123,143,171,218  [n-defe09cdbd]  9 terms; 0 (transform, A) hits
== 0,1,1,1,2,2,3,4,5,6,9,9,12,13  [n-f7eda063a5]  14 terms; 3827 (transform, A) hits
  A008483  id    11/14 terms (ours from 0, theirs from 2)  Number of partitions of n into parts >= 3.
  A026796  id    11/14 terms (ours from 0, theirs from 5)  Number of partitions of n in which the least part is 3.
  A058724  +1    11/14 terms (ours from 2, theirs from 4)  McKay-Thompson series of class 59A for the Monster group.
  A016085  +1    10/14 terms (ours from 0, theirs from 7)  a(1) = 1; a(n+1) = floor((sum{k=1 to n} a(k)^3)^(1/3)).
  A018049  +1    10/14 terms (ours from 0, theirs from 2)  Powers of fourth root of 2 rounded to nearest integer.
  A029055  +1    10/14 terms (ours from 0, theirs from 2)  Expansion of 1/((1-x)*(1-x^3)*(1-x^8)*(1-x^10)).
  A033295  +1    10/14 terms (ours from 0, theirs from 7)  a(n) = [ Gamma(sqrt(n)) ].
  A035397  +1    10/14 terms (ours from 0, theirs from 1)  Number of partitions of n into parts 7k+1 or 7k+3.
# CONTROL (one term jittered, 680 copies): any >= MIN_RUN: 354/680; all terms: 13/680; as long as the original: 216/680
#   n-9d52f2ff63: any 40/40, all terms 0/40, as long as original 0/40
#   n-541578afc5: any 18/40, all terms 0/40, as long as original 5/40
#   n-541578afc5: any 13/40, all terms 0/40, as long as original 13/40
#   n-890f91be54: any 40/40, all terms 0/40, as long as original 16/40
#   n-434e7dde03: any 0/40, all terms 0/40, as long as original 0/40
#   n-8e641247a7: any 4/40, all terms 0/40, as long as original 4/40
#   replay_batch18: any 36/40, all terms 2/40, as long as original 26/40
#   n-03be0a205a: any 38/40, all terms 0/40, as long as original 17/40
#   n-8c29536aa3: any 36/40, all terms 0/40, as long as original 36/40
#   n-ad9e1b1ee7: any 40/40, all terms 0/40, as long as original 31/40
#   n-62a8be22eb: any 10/40, all terms 4/40, as long as original 4/40
#   n-7146c14902: any 0/40, all terms 0/40, as long as original 0/40
#   n-a9df265f62: any 3/40, all terms 0/40, as long as original 3/40
#   n-cc6fee8f66: any 0/40, all terms 0/40, as long as original 0/40
#   n-eddd465a5b: any 36/40, all terms 7/40, as long as original 36/40
#   n-defe09cdbd: any 0/40, all terms 0/40, as long as original 0/40
#   n-f7eda063a5: any 40/40, all terms 0/40, as long as original 25/40
```
