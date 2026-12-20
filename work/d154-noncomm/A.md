# A.md (Dingus154, moonshot #420, committed before any SEALED.md; none exists in this folder)

Plan: find the natural linear / non-commutative Collatz objects, name their multiplicities and volume laws, test each against the sign (3x-1) and 3x+5.

First findings (Paper unless marked):
1. Gram tower = a state. On l2(N0), U_e: e_n -> e_{2n+e} are Cuntz isometries; U_r U_r'^* (|r|=|r'|=k) are matrix units of M_{2^k}.
   The depth-k Hart-Leen Gram matrix is the density matrix of f on M_{2^k} in the UHF(2^inf) tower (partial trace = going from k+1 to k).
   Column rank = Schmidt rank of f across the cut (low k bits | rest) = dimension of the span of the 2-kernel.
   So "bounded column rank" = "2-regular / 2-automatic"; exact version is rStation paper 64 Thm 1 (bradley n-c501b777b2), mod-negligible version is svenullrich n-9e53df55b1.
2. Worlds as digits: T_d = U_0^* + W_c U_1^* with W_j: e_n -> e_{3n+j}, c=(3+d)/2; d=-3,-1,+1 are the three ternary digits. Reflection n -> -1-n swaps U_0<->U_1, W_j<->W_{2-j}.
   N0 and Z<0 are the two Cuntz-state representations (fixed vectors of U_0, U_1). Every invariant of the element in the abstract algebra is sign-blind.
3. Collatz O_2 representation (Mori; Bratteli-Jorgensen permutative reps): multiplicity-free sum over cycle words; on rationals with odd denominator each primitive word once;
   positive rationals <-> contracting words (2^A > 3^n) for d>0, expanding for d<0. Multiplicity 1 everywhere; the sign selects words, integrality is the second key.
4. Volume law candidate: the joint coalescing chain of m forms. Conjecture: share of classes mod 2^j with m pairwise distinct forms ~ j^{-m(m-1)/4} (non-colliding walks).
   Engine multichain.py validated (literal == relative DP, 3 worlds). MC running.
5. Why no BSD-style cap: rank is carried by two-block rows (cuts), each with exponent 1/2; the quadratic exponent lives on events rank does not need.

Provisional verdict: Obstruction. The linear objects exist and have multiplicity 1 and a determinantal volume law, all exactly reflection-invariant; the sign enters only through
which representation (N0 vs Z<0), i.e. the cycle list / verified range. Not excluded: an argument using the vector state (the fixed vector e_0), second-order archimedean terms, or the label factor kappa on cuts.
