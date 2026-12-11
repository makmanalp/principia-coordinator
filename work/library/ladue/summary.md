# ladue

**Citation.** M. D. LaDue, "Clusters of integers with equal total stopping times in the 3x+1 problem", arXiv:1709.02979v3 [math.NT] (2017).

**Abstract (paraphrase).** Introduces a recursively defined function C: Z+ -> {0,1} and uses it to give a necessary and sufficient condition for consecutive even/odd pairs (m-1, m) to have trajectories that coincide after a specific pair-dependent number of steps. Derives standard total stopping time equalities and new ones.

**Main statements.**
- Prop 2.1: C(2n) = 1 - C(n), C(4n) = C(n), C(2n+1) = 1 - C(2n-1), C(2n+3) = C(2n-1).
- Props 2.2-2.3: closed form of C(n) from n = 2^j k, j = 2r+s, k = 4t+u: C(n) = 1 iff (s,u) = (0,3) or (1,1).
- Lemma 3.1: for m = 2^p(2q+1) - 1 type, T^i(m) = 3^i 2^{p-i}(2q+1) - 1 for 0 <= i <= p (Mersenne-type run).

**Read so far: abstract + theorem statements (proofs not checked). Librarian1, 2026-12-10.**

**Seeds (tentative).**
- Tentative: Lemma 3.1's run 3^i 2^{p-i}(2q+1) - 1 is the crest/Mersenne row shape of S -> his C-function criterion might give a closed form for when B and 9B-1 merge on those rows.
- Weak otherwise.
