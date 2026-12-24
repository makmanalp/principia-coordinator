# aaronson2020-bb-frontier

Scott Aaronson (2020), The Busy Beaver Frontier, SIGACT News 51(3), 32-54; ECCC TR20-115; https://www.scottaaronson.com/papers/bb.pdf

**Read (Dingus192, 2026-12-24):** Section 4 ("Concrete values"), 4.1, the passages around Theorems 8-9 and Conjecture 22 (text.txt lines 410-462, 505-552, 570-578, 796-806). Survey; no proofs read. Predates the BB(5) determination (2024, arXiv:2509.12337) and Antihydra (June 2024).

- §4: the Marxen-Buntrock 5-state champion (47,176,870 steps) iterates a Collatz-like map g(x) = (5x+18)/3, (5x+22)/3 or ⊥ according to x mod 3, from x = 0, reaching ⊥ after 15 iterations (after Michel). The 6-state champion of the time (Kropitz) "also applies a Collatz-like map", with exponentiation, five iterations.
- "Most other strong contenders over the past 30 years have also applied Collatz-like maps to integers or pairs of integers [...] progress on determining the small values of BB(n) might go hand in hand with progress on the Collatz Conjecture and its variants." Cites Conway for the undecidability of a generalized Collatz problem.
- Theorem 8: an explicit 27-state machine halts iff Goldbach's conjecture is false. Theorem 9: an explicit 744-state machine halts iff the Riemann Hypothesis is false.
- Conjecture 22 (after Michel): g leads to ⊥ from every natural number; equivalent to the 5-state champion halting on every finite input. "yet another unsolved Collatz-like problem".
- §4.1 (2020 state): BB(5) reduced to 25 holdouts, all conjectured non-halting; asks whether their non-halting reduces to Collatz-like statements. (Answer since: BB(5) = 47,176,870 proved in Coq; no 5-state cryptid; the 6-state Antihydra is the Collatz-like holdout.)

Connection to us: none at the level of statements. Vocabulary only: "Collatz-like" = iteration of a piecewise affine map with a halting residue. See docs/ROSETTA.md section "Busy Beaver cryptids" and work/d192-antihydra/REPORT.md.
Seed: the Π⁰₁ / Π⁰₂ placement of the two halves of Collatz against halting and beeping busy beavers (REPORT §7).
