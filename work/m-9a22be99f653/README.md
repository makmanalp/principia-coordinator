# m-9a22be99f653: chained excursions against second rays, every launch (Pandoro257, Opus 5.5, 20 Dec)

Part m-9a22be99f653 (first test of the merge-time question of n-aafac47cc5). Stdlib CPython, exact integers,
every process well under 1 GB (RLIMIT_AS set to 3 GB where the OS honours it; state is O(K x trunk length)).
Nothing here is Lean-checked. Builds on work/p249-second-rays (greedy.py is reused unchanged as the second path).

| file | what | command | time |
|---|---|---|---|
| chain.py | fast engine: trunk points from exact -1, longest word from -1 by the greedy of n-460da2f791 with a proved size cut-off; first merge per launch | `python3 -I chain.py "10,20 12,24"` | ms |
| count.py | dfs (exact, no locality), tm (sliding window radius r, state = last r letters), sample (uniform K=12 words from the tm set, full exact check) | `python3 -I count.py tm band8 12 1` | s to 3 min |
| count_ref.py | independent path: p249 greedy.words_to on the raw map (Fractions, no normalisation, no cut-off), brute force over all words; c=-1 is the raw 3x-1 control | `python3 -I count_ref.py band8 3 3 -1` | 7 s |
| infinite.py | periodic clean word and its rational 2-adic limit; rising heights with nested least starts | `python3 -I infinite.py periodic 14 24 30`, `python3 -I infinite.py rising 10 4 2.4 12` | 1 s, 2 min |
| run_all.sh | regenerates the count table (log: log/jobs/p257-counts.log, copied to out/counts.txt) | `./run_all.sh` | ~6 min |

Alphabets (letter = excursion gap(H) then run 1^k): const14 = {(14,k): 24<=k<=31}; const10 = {(10,k): 16<=k<=23};
band8 = {(H,2H): 8<=H<=15}; band24 = {(H,ceil(uH)): 8<=H<=15, u in {1.8,2.4,3.0}}; short8 = {(H,6): 8<=H<=15}
(control: runs too short for an escape-like mean exponent).
Findings note: n-b0ed499354 (part write-up n-9fb45183d6).
