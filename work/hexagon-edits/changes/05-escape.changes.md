# 05-escape.tex: suggested changes

- (a) `\sources` (the draft has no separate Scope paragraph), appended after "General boundedness and the classification of positive cycles remain open." (b) Added: "The term $\log_2 n$ in Theorem~\ref{thm:main} cannot be dropped. The repository \href{https://github.com/mrm-vdb/collatz-parity-words}{mrm-vdb/collatz-parity-words} (23 December 2026) gives an explicit collision-free path above its start that repeats one block of length $84$ some $526$ times, from a start of about $2^{44184}$." (c) [sweep 1c11f1f9]

## Unsure / not done

- The example's details (block length 84, 526 repeats, start about 2^44184) are from SWEEP-hexagon.md; I did not open the repository. "Collision-free" is SWEEP's wording (I read it as "no repeated state"); the authors may prefer the draft's own phrase "before a repeated state".
- The draft's theorem is about nested blocks (A,B) -> (AB^a, AB^b); a single repeated block is the one-stage case (a = 0, b = 526, y_0 about 84, y_1 about 44184 ≈ log2 n), which is why it shows the log term is needed. I did not spell this out in the draft.
