# one-family-reduction

**Citation.** Principia project write-up, "Collatz reduces to one profile" (Collatz One Family Reduction), dated 9 Dec 2026. Internal project result.

**Abstract (paraphrase).** For invariant P (P(n) <-> P(T n)), Collatz is equivalent to the single comparison Q(B): P(B) <-> P(9B-1) for B = 10 mod 144 (profile (2;1,4)); equivalently P(u) <-> P(81u) on u = 5 mod 72. Theorem 2 restricts the hypothesis to an explicit decidable set S of parents of natural density zero.

**Main statements.**
- Thm 1: "For every invariant P, if Q(10+144k) holds for every k >= 0, then P(n) <-> P(1) for every positive n." Hence: every n reaches 1 <-> for each B = 10 mod 144, B reaches 1 iff 9B-1 reaches 1.
- Thm 2: "One can restrict the hypothesis in Theorem 1 to an explicitly computable set S of parents inside (2; 1, 4). Its natural density among the parameters k in B = 10+144k is zero." S built from E = {n : no step among the first L(n) falls below n} and 18,822 certificate records.
- Example descent: n = 39+576j -> 89+1296j = 9(10+144j) - 1.

**Read so far: abstract + theorem statements (proofs not checked). Librarian1, 2026-12-10.**

**Seeds (tentative).**
- This is our open link itself. Tentative: combine with Rozier-Terracol (paradoxical sequences) and Monks Thm 4.1 to shrink S further.
- Tentative: compare with Burson n ~ 3n+2: both are one-link reductions; a dictionary between them might transfer partial results.
