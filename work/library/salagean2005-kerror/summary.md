# salagean2005-kerror

Salagean. On the computation of the linear complexity and the k-error linear complexity of binary sequences with period a power of two. IEEE Trans. Inform. Theory 51(3) 2005. Copy held: the author's repository version (fetched by the user 20 Dec 2026). Read: abstract, Section on finite sequences, statement around Theorem 5.4; proofs not checked.

- Games-Chan can be modified to compute the linear complexity c(s) of a binary sequence of period 2^n in linear time from only 2c(s) terms.
- Stamp-Martin and Lauder-Paterson can be modified, without loss of efficiency, to compute analogues of the k-error linear complexity for FINITE binary sequences viewed as initial segments of infinite sequences of period a power of two.
- Lauder-Paterson (quoted): the whole error linear complexity spectrum {(k, c_k)} of a period-2^n binary sequence in O(l (log l)^2) bit operations; a costed version exists (cost vector per position).
- Why it matters here: makes the Stamp-Martin benchmark usable on a finite window (initial segment) instead of a forced periodic extension, and the costed version allows weighting positions by Hankel multiplicity. Benchmark tool; nothing about arithmetic sequences. See stamp-martin1993-kerror.
