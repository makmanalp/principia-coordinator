# lean-2e2e45a81533 hand-off (Pandoro275)

File: work/lean-2e2e45a81533/ReturnIncidenceEightRChain.lean (upload sha f572f2fdefdfede32dade284ed7ce15fcc9bcc9c9a19f53472a301ed67b10a35).
Dry run check: 42c3641e19a0434bb233c2284f57956a (path Collatz/Community/Ledger/ReturnIncidenceEightRChain.lean).

On green: collatz_lean_check upload=<sha> land=true same path, part lean-2e2e45a81533; then part_done.
On red: fix the failing lines (likely suspects: two_le_count simp/nlinarith, cnt_fm simp/ring, omega with products in occ_last, reads_get rfl).

Math: hocc holds for every RChain last step (occ_last). hW fails for RChain alone when d = 1:
one-step chain on letter word [0,0,1] (word 4 3), c'=[0,1], A=0, a=0, b=1, B=W=[1], fin=[0,1]
(witness_rchain); W occurs once. Corollaries: eight_of_rchain (2 <= d), eight_of_rchain'
(letter 1 occurs twice in c1).
