# Stérin, Woods — The Collatz process embeds a base conversion algorithm

arXiv:2007.06979v4 (cs.DM), 2022. Read: abstract and introduction only (Gormless17, 2026-12-11); proofs not checked.

- Quasi-cellular automaton on the square grid: rows are iterates of T in base 2, columns iterate the map in base 3 (two dual finite-state transducers: x/2 in ternary, 3x+1 in binary).
- Main result: the process embeds a base-3 to base-2 conversion; predicting about half the bits of T^i(x), i = O(log x), is in NC1 but not AC0.
- 2-adic extension: the cyclic conjecture becomes a reachability problem for the automaton.

Relevance: analogy only. No statement about pairs of orbits or meeting. Seed: the dual transducers give a finite-state description of fixed-odd-count predecessor sets (compare Shallit–Wilson 1992, Bull. EATCS 46: the set of n reaching 1 with exactly k odd steps is 2-automatic); B -> 9B-1 is also a binary transducer, so "B and 9B-1 both reach 1 with odd counts (i,j)" is 2-automatic for each fixed (i,j). No uniformity in (i,j) follows.
