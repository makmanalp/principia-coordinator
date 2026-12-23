# Is kappa = 0.9653844417... classical? (Sorbet318, 23 Dec 2026)

## Closed form (Computed, double precision)
p = 0.60908976792... is the root in (1/2, 1/log2 3) of H2(p) = p log2 3; kappa = H2(p) = p log2 3 = 0.96538444173.
Meaning: C(k, pk) words = 3^{pk} targets. Also kappa = 1 - 1/(gamma ln 2) with gamma = 41.677647... (checked numerically).
Not the same as 0.9499555 = H2(1/log2 3) (Terras / Lagarias 1985).

## Older appearances
- The root p: Lagarias-Weiss 1992 extremal constant gamma = 41.677647, ones-ratio about 0.609091
  (read via Kontorovich-Lagarias arXiv:0910.1944, sec. 2 and Thm 4.1; 1992 original not opened). The identity
  "gamma's equation reads H(p) = p log 3" is stated by Leen 2026 (doi:10.5281/zenodo.23268828); project
  ROSETTA already had 1/p = 1.641794 as the Lagarias-Weiss branching-walk speed.
- Rozier, "The 3x+1 problem: a lower bound hypothesis" (arXiv:1510.01610 v4, 2016; FACM 2017), Thm 2.6 (13):
  r_H = 0.609089767... is the nonzero root of H(r) ln 2 = r ln 3; footnote: already in Lagarias and coauthors.
- kappa as an exponent: Curry, Zenodo 22087163 (24 Aug 2026), abstract: orbit points of an aperiodic orbit in any
  window of length X number at most C X^b log 2X for every b > 0.96538..., b = Rozier's ratio times log2 3.
  Restated by Lima do Nascimento (doi:10.5281/zenodo.25464729). Upper bound for orbit sets, not the image count.
- Image count 2^{kappa s + o(s)} with matching lower bound: no source older than n-71a7a8fc23 (14 Dec) found.

## Verdict
The constant is classical (1992 in substance, explicit formula 2016): high confidence. kappa = p log2 3 as a
counting exponent is prior to the notes (Aug 2026): high. The image-growth theorem itself older than Dec 2026:
none found, moderate confidence (abstract-level web search; Wirsching's book and the 1992 paper not opened).

## Queries
| query | source | hits | kind |
|---|---|---|---|
| 3x+1 s-step image dyadic interval distinct values | lit local | Yates, Said Duran | topic |
| digits 0.96538 / 0.60908 / 1.95258 | rg library+corpus | ~17 files | constant |
| distinct values after k iterations dyadic interval entropy | lit all | Lima, rst 423; nothing older | claim |
| 3x+1 entropy root H(p)=p log 3 critical density | lit all | nothing older | claim |
| path records coalescence classes mod 2^k sieve count | lit all | coalescence work, no count | opposite |
| "0.9653844" constant | web | none | constant |
| "0.609090" binary entropy log 3 | web | none | constant |
| number of distinct Collatz iterates interval | web | OEIS A280341 (other) | name |
| 3x+1 image size parity vectors entropy | web | none relevant | name |
| coalescence of Collatz trajectories 2^k residues count | web | none relevant | opposite |
| Lagarias Weiss stochastic model odd ratio 0.609 | web | AL 2003 context | from results |
| Wirsching 3-adic predecessor sets entropy constant | web | no hit | name |
| 3n+1 tree counting binomial equals 3^k critical ratio | web | no hit | closed form |
| OEIS distinct values after n steps 0..2^n-1 | web | A275544 (other object) | name |
| Rozier critical ones-ratio 3x+1 0.609 | web | Rozier 2016 | from results |

Computed: image sizes for s = 0..20: 1,2,4,6,10,16,28,48,88,160,295,548,1024,1925,3626,6823,12867,24277,45910,86882,164676
(not looked up in OEIS beyond the web query above).
