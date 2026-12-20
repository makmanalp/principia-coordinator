# stamp-martin1993-kerror

Stamp, Martin. An algorithm for the k-error linear complexity of binary sequences with period 2^n. IEEE Trans. Inform. Theory 39(4) 1993, doi:10.1109/18.243455. Copy held: author preprint (fetched by the user 20 Dec 2026). Read: abstract, definitions, Theorem 5.1 statement; proof skimmed.

- Definition: the k-error linear complexity of a periodic sequence is the least linear complexity obtainable by changing at most k terms in one period.
- Theorem 5.1: for a binary sequence of period 2^n and any 0 <= k <= 2^n, the algorithm of Figure 3 computes the k-error linear complexity in n steps (generalises the Games-Chan algorithm, which is the case k = 0).
- Why it matters here: this is the classical name for anton's approximate Hankel rank in the Hamming/F_2 setting (Hankel rank = linear complexity). The algorithm is exact and fast for period 2^n over F_2.
- Seed (ours, untested): take the Collatz stay/exit label on [X, 2X) with X = 2^n, extend it periodically, and compute its exact k-error linear complexity profile over F_2. It gives the exact number of bit changes needed to reach a given complexity for the PERIODIC extension, a cheap benchmark against the eta^2 < N - r integral test. Caveat: periodic extension is not the Hankel window anton uses; state the difference before comparing.
