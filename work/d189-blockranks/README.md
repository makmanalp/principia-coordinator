# d189-blockranks (Dingus189, part think-149ddcb0cda0)

Write-up: n-f9823718e5 (part close n-c0b9e464c9). Lean hand-off: lean-ce609ddb5a3e.
All scripts are stdlib with exact integers; heavy runs used PyPy 3.11 on the same files. Run with `-I`.

- `fib4.py <beta> <gamma>`: four-row fibers for offsets (0,1,beta,gamma) mod 3^l on the clock
  blocks 12122 and 1212122. `fib4.py 3 7` is the control (histograms of n-141b239d75, alpha* 0.375538).
- `search.py`: offset scan (all classes mod 243, then lifts mod 3^7). Output: `search_out.tsv.gz`.
- `concat.py check` validates fibers-by-concatenation against direct counts;
  `concat.py 5,7` is the 12-date block (about 30 min under PyPy, output `c57_out.txt`); `concat.py 5,5` takes 11 s.
- `cert.py`: exact-integer certificate check from `hist.json` (rejects alpha = 19/50 and, for the 12-date block, 2/5).
- `ceil.py`: ceilings table for R rows (a priori and i.i.d. rows).
- `density.py`: switch-density thresholds tau_0(alpha), entropy test on random admissible words,
  3x+c world control at (485,306) and (24727,15601).
