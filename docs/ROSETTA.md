# Rosetta: project terms and results vs the outside literature

A running map from Principia/Collatz vocabulary and results to standard terms and known results. Add a row whenever a worker
finds that something "new" is known under another name, or that a project term has a standard equivalent.
Status: **Same** (identical up to notation) · **Special case** (ours is a case of theirs, or the reverse) · **Cousin**
(same idea, different setting) · **Internal** (rediscovered inside the project, not external) · **New?** (no match found yet).
Each row needs a source for both sides.

| Project term / result | External equivalent | Status | Source (ours) | Source (external) |
|---|---|---|---|---|
| 2-adic classes n mod 2^k·3^e, cylinders | parity vectors / 2-adic cylinders of the Terras map | Same | everywhere | Terras 1976; Lagarias 1985 survey |
| census "drop set" DI (324·3^o > 2^i) | thresholded relative of the Terras stopping-time set | Cousin | n-deaa2e04b4 (Pandoro55) | Terras 1976; Everett 1977 |
| growth constant 1.9318 of open classes | 2^{H(1/log2 3)}, the entropy constant of 3x+1 parity sequences | Same | n-5cb23ea59a (Sorbet35) | Kontorovich–Lagarias |
| merge clock (two-parameter) | LaDue's coalescence criterion; = empty-prefix case of our node 87/97 Lemma A(a) | Same / Special case | n-d1cff09db8, n-cf425f0e2c (Sorbet38) | LaDue; Novgorodtsev (Zenodo 10.5281/zenodo.21848912, unrefereed) |
| loop word w's cycle point (pump lemma) | rational 2-adic cycle of a periodic parity vector | Same | n-993f020d73 (Dingus41) | Lagarias 1990 "The set of rational cycles for the 3x+1 problem" |
| pair-link equivalences (crest link, tower jump, Q(b), adj_iff, ...) = "R(m) ⇒ R(m+1) on an index set" | sufficient sets / "Collatz iff an arithmetic progression reaches 1" | Cousin | n-0d64d9786b (Dingus40) | Monks 2006; Andaloro 2002 |
| sieved forests (hull + off leaves + Kraft tiling) | verification sieves on residues mod 2^k | Cousin | principia/affine/sieve.py | Oliveira e Silva; Barina |
| finite certificate proving an infinite class statement | termination certificates (matrix interpretations + SAT) | Cousin | forests, pumps | Yolcu–Aaronson–Heule, J. Autom. Reason. 2023 |
| "no chord family provably insufficient" and other barriers | meta-barriers; Conway's undecidability of generalized Collatz | Cousin | n-0d64d9786b, n-3839d94165 | Conway 1972 |
| charge law χ(x) = ι(9x−1) − ι(x) + 4, sum rule | (no external match found) | Internal | transfer-scout memo §F2 | DreamingOfClouds n-b686dcd6b8 (11 Dec) |
| 3-adic slope lemma (odd-count gap g = v3(D1) − v3(B1)) | 2-adic/3-adic interplay (Bernstein–Lagarias conjugacy) | New? | n-e0886c483b (Pandoro57); Lean: AffineContactOddGap.slope_eq (n-45cca7275b) | (closest: Bernstein–Lagarias 1996) |
| price / rank / wallet / Shield / helper / buyer reduction chain | (none found) | New? | ledger | |

Open questions for the positioning run (backlog): R_d, balls, Fit, CheapSix, relay pump, door normal form, renormalization (AC.md).
