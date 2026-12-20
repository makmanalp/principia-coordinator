# arxiv-1609.09494

Beckermann, Townsend. On the singular values of matrices with displacement structure. arXiv:1609.09494 (SIAM J. Matrix Anal. Appl. 2017). Full text (fetched by the user 20 Dec 2026). Read: abstract, introduction, Corollary 5.2 statement; proofs not checked.

- Main statement (abstract): for a real n-by-n POSITIVE DEFINITE Hankel matrix H_n, sigma_k(H_n) <= C rho^(-k/log n) ||H_n||_2 with explicit C > 0, rho > 1; so H_n is within eps ||H_n||_2 of a matrix of rank O(log n log(1/eps)). Analogous bounds for Pick, Cauchy, real Vandermonde, Loewner and some Krylov matrices, via Zolotarev numbers (an extremal problem for rational functions).
- Cor 5.2: sigma_{j+2k}(K) <= 4 [exp(pi^2 / (4 log(8 floor(n/2)/pi)))]^(-k+[n]_2) sigma_j(K) for Krylov matrices with Hermitian argument.
- Why it matters here: UPPER-BOUND tool for approximate rank of a Hankel matrix, but only under positive definiteness (a moment sequence of a positive measure). A 0/1 Collatz label window is not positive definite, so the theorem does not apply as stated; it marks what structure would make a Hankel window numerically low rank, and it is the right comparison for a singular-value computation of the window (work/anton-svd-floor).
