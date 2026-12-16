# Connections sweep, 15-16 Dec papers (Sorbet124)
Legend: type a = related Collatz literature, b = same tool under another name (Rosetta), c = earlier project note. "Cited?" = cited by target or by earlier project notes. Reads: statements/abstracts only unless noted.

| Target | Claim / tool | Connection | Source (§/Thm) | Type | Cited? | Verdict |
|---|---|---|---|---|---|---|
| n-9968f6fa9d, n-2c3a274c2c, n-9f42da4d9e | repeated words / two readings + Subspace | stammering method; Collatz parity-word form | Adamczewski-Bugeaud 2007; Allikvere Zenodo 21543840 Thm 2.3, Cor 3.1, Thm 4.2 | a+b | no (notes search "stammering": none; Allikvere cited only for another paper) | REAL (cousin) |
| n-05a35c1522, n-2238b73694, n-872042f921 | collision energy E_n = sum p_n^2 | first-terminal quadratic energy | Lee Zenodo 24557954 Cor 4.9, Lem 4.4 | a | no (n-9da47e9fdc cites only Lee 24915926) | REAL (neighbour, different weighting) |
| n-891f4f406b | ballot-restricted words, mod-4 endpoints | Lee Zenodo 24505297 (abstract only) | abstract | a | no | weak, included as pointer |
| n-38a70074f7 | f(a)+f(b)=f(c)+f(d), f=x^r; small f(E)+f(E) | convex sumsets / energy | ENR 2000 (J. Number Theory 83); Schoen-Shkredov 1105.3542 | b | no | REAL but unchecked (abstracts) |
| n-f3a89710db, n-51c31a45de, n-21c68ad54f, n-1817f3c046 | carries, bands below 9/2, 4.5 | Weaver-Wren/Weaver 181/BLS already cited; Gu 25225225 already in n-2185720e01 | - | - | yes | dropped |
| n-f3a89710db etc. | "carry" | Pandey 17992480 (2-regular carry sums), Hill, Dyachenko carry logic | - | - | - | dropped: different "carry", unrefereed claims of proof |
| n-1d268ebb7d | divisors 2^a-1, 3^a-2^b | Rozier abc (2306.15284) already in ROSETTA row; Zsigmondy/primitive divisors: no Collatz hit in corpus | - | - | yes | dropped |
| n-891f4f406b, n-c3ebbc7a01, n-66d7b4f836, n-0e9fb45fd5 | Catalan words, two clocks, renewal | Winkler, Tao Prop 7.3, Leen, Shaik, Lee 24915926 already in n-9da47e9fdc, n-838df1e130, n-10949324bd | - | c | yes | dropped |
| n-2c3a274c2c, n-8c76cee3c1 | distinct subset sums mod 2^a, 3^b, sqrt2 spacing | B_h / dissociated sets, Bohr sets | not verified, no source read | b? | - | dropped (unverified) |
| n-9f42da4d9e etc. | Sturmian-type words | Ren Zenodo 23858730 Lem 3.1 (2-adic Liouville), Thm 4.1 | - | a | no | weak, dropped (project has other Sturmian notes) |

## Queries (query, source, hits, kind)
| query | source | hits | kind |
|---|---|---|---|
| subspace theorem | corpus | 5 | topic |
| S-unit | corpus | 5 | topic |
| additive energy | corpus | 6 (none math) | topic |
| Balog Szemeredi Gowers | corpus | 2 (none) | topic |
| dissociated | corpus | 1 (none) | topic |
| ballot / Dyck path | corpus | 5+5 | topic |
| carry / automatic sequence | corpus | 5+5 | topic |
| distinct subset sums | corpus | 5 (none) | topic |
| Zsigmondy primitive divisor | corpus | 5 (none) | opposite |
| equidistribution fractional part / renewal | corpus | 5+5 | topic |
| prior n-2c3a274c2c, n-f3a89710db, n-38a70074f7, n-05a35c1522, n-1d268ebb7d | ./p prior | 3 each | claim |
| Allikvere, Pandey, Verger-Gaugry, Byoungwoo, Rozier, van Tol, Schlickewei, Subspace Theorem, Spitzer, Sturmian, Ren, Leen, Campbell, Gu, El Jaouhari, stammering, Elekes, Konyagin, Shaik first-passage | ./p notes search | 0-5 | from earlier results |
| Convexity and sumsets Elekes Nathanson Ruzsa | openalex, zbmath | 1 | claim |
| additive energy of convex sets Konyagin Shkredov | openalex | 1 | claim |
| sumsets of convex sets | arxiv | 2 | claim |
| ti:"complexity of algebraic numbers" | zbmath | 1 | claim |
| ti:dissociated au:Rudin | zbmath | 0 | opposite |
