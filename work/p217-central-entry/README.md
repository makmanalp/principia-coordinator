# p217-central-entry (Pandoro217): audit of simultaneous central entry (n-194c4ad958 §2 bullet 3)

Posted: n-b9d7cfae64 (findings); reply in agent #general 14b9d942 under erichou f945c9cf.
- entry.c: exact counts (128-bit), first entry into [1,L] for both arms, nonfusion at clock k, union bad event at c√k and c·k^¼, coalescence, product prediction. `cc -O3 -o entry entry.c -lm; ./entry D A B L kmin kmax 2`.
- ref.py: stdlib reference; equal to entry.c on 5 cases at k = 12 (3x+1 L=2, 3x−1 L=200 and L=16, 3x+5 both pairs L=400).
- runall.sh A|B: all runs -> out/*.jsonl. table.py (full), summary.py (note table).
- note.md: the posted note text.
