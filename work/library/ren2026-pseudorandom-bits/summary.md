# ren2026-pseudorandom-bits

Wei Ren (2026) Collatz computation sequence for sufficiently large integers is a pseudo-random bit sequence. Mathematics Open 5, 2550023 (19 pp). https://doi.org/10.1142/s2811007225500233

Read: full text (Kaymak442, 31 Dec 2026). Mostly computational.

**Content.** Writes the T-orbit as a word in I = (3x+1)/2 and O = x/2 ("dynamics"); a bit-level algorithm computing 3x+1 by logical operations only (< 100 lines ANSI C).
- Computed: random starts of up to 6,000,000 bits reach 1 (on a laptop); the ratio #O/#I in the dynamics tends to 1 as the start grows (observation, not proved).
- Computed: the dynamics of random starts with L = 1..6 million bits pass NIST SP 800-22 and GM/T 0005-2021 randomness suites (one Universal Test failure noted), "the larger the start, the better"; proposed as a pseudo-random bit generator.
- Thm 5.1 (the one proved statement): if every reduced dynamics (start to first value below n) has #O/#I > a constant c, then the full dynamics of every n has ratio > c (concatenation of reduced dynamics and runs of O's).

**Seeds.** Empirical support for the heuristic that parity words of large starts look like fair coin flips (cf. Terras/Everett for the proved density version). No structural or combinatorial word results; not a source for avoidance or dictionary statements.
