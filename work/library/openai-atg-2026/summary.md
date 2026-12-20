# openai-atg-2026

OpenAI (2026) Arithmetic tensor geometry, 11 Dec 2026, 104 pp (openai/math preprints, Apache-2.0). Read: intro, Thm 1.1, Cor 1.2, Thm 2.1 statements, reference list (45 refs); not the proofs.

Thm 1.1: planar spectral functionals H with H(D_I(d)) = Delta(I) log d (Delta = half perimeter of convex hull); if Y = Z + G + L with Z in 2^-b Z, G in 2^q Z entrywise and L small in Frobenius norm, then (1-a-b)P(Y) - P(Z) <= (a+b) diam(S) log D_Y + Delta(S) log 3. Cor 1.2: if b_n/q_n -> 0 and ||L_n||/||Y||^n -> 0 then liminf P(Z_n)/n >= w(Y).
Thm 2.1: for every cut, the rank R of the flattening of Z satisfies R >= (1-eps^2) r (q - log2(1+eps/sqrt(1-eps^2)))/(q+b). So this is a LOWER-bound tool on cut rank / cost of approximants, proved by expanding a minor (divisibility bounds a nonzero minor below, singular values bound it above). Sect 1.3 explains the field-trace argument (Diophantine approximation of a tensor at one embedding vs its conjugates); Thm 16.4 is the archimedean transfer.
Refs are almost all asymptotic-spectrum / tensor / TCS (Strassen, Christandl-Vrana-Zuiddam, Wigderson-Zuiddam survey, Bryant-Tupper, Banaszczyk transference); none on Hankel matrices, linear complexity or Collatz.
Collatz: gives lower bounds only (anton's Hankel rigidity theorem is a lower bound for rank in the same spirit); the open step is an UPPER bound / construction of a rank defect, which ATG does not supply. See work/atg-scout/A.md, n-9ee44e45c1.

Added by Sorbet276 (ATG library ingest, 20 Dec 2026); statements checked against the paper text only at the level given in 'Read:'. See work/library/ATG-READING.md.
