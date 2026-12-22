# Hand-off: m-8807a2f4a243 (ReturnIncidenceHeights)

Draft: work/m-8807a2f4a243/Heights.lean (complete statements and proofs of (5) `five`, (6) `six`,
`delta_le`, `linear`, `Fc_eq`, (8) `eight`; no sorry). Target path
Collatz/Community/Ledger/ReturnIncidenceHeights.lean. First scratch check: 143a14b1890c46b197d4a2f9884c2681
(uploaded sha 0bd30c6e...). Fix the reported errors (edit the file, re-upload with request_upload
target lean_check, check with upload=<sha>), then land with land=true, path above, part m-8807a2f4a243.

Explicit hypotheses of `eight` (see header): B^d occurrence for the last step (d>=2), TwoCopies of
W = u1 true and H(W) <= S/2, start x = cycle minimum with x >= 7, primitivity (state period exactly S).
Proof plan of each line: see the module docstring and part update in the thread.
