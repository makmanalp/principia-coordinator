# meidl-niederreiter2002-kerror

Meidl, Niederreiter. Linear complexity, k-error linear complexity, and the discrete Fourier transform. J. Complexity 18 (2002) 87-103, doi:10.1006/jcom.2001.0621. Full paper (fetched by the user 20 Dec 2026). Read: abstract, Definition 1.1, Prop 1.1, Prop 2.1, Thms 3.1, 3.2, 4.1, Cor 4.1, 4.2 statements; proofs not checked.

- Definition 1.1: L_{N,k}(S) = least linear complexity after altering at most k terms of an N-periodic sequence over F_q.
- Prop 1.1 (quoted): for N = 2^n the expected linear complexity of a random N-periodic binary sequence is N - 1 + 2^(-N).
- Prop 2.1 (Blahut): for gcd(N, q) = 1 the linear complexity equals the Hamming weight of the discrete Fourier transform of one period.
- Thm 3.1, 3.2: for prime N, exact counts of sequences with given linear complexity and the expected value E_{N,0} = (N-1)(1 - q^(-l)) + (q-1)/q, l the order of q mod N.
- Thm 4.1, Cor 4.1, 4.2: exact counts and expected k-error linear complexity for prime N in special cases (e.g. q a primitive root mod N, 1 <= k <= (N-1)/2); Section 5 gives lower bounds for E_{N,k} in general.
- Why it matters here: the random benchmark. A generic sequence keeps linear complexity close to N even after k changes; a Collatz label with a rank defect after few changes would be far from generic in this exact sense. LOWER-BOUND/benchmark tool only; nothing about automatic or arithmetic sequences.
