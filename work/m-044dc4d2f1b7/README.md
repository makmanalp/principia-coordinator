# m-044dc4d2f1b7: two-level cycles for all large K (Pandoro379, 23 Dec 2026)

Stdlib scripts (python3 -I), exact integers except the KLambda / threshold floats:
- `census.py DMAX XMAX` > census_401_6000.txt: two-level coprime-clock 3x+d cycles (d <= 401, 3 not | d, odd starts
  <= 6000, <= 2000 for d >= 61): J of n-a7c37eea63 (2) (clique lower bound, greedy upper bound, band value
  ceil(2K/(K - j*))), convexity E >= 0, zeros of E, window patterns (cnt, digit list) and the residue check.
- `words.py S K TRIES SEED`: random two-level words at a shape, each the clock of a genuine 3x+c cycle,
  c = 2^S - 3^K; convexity and J. Used at (65,41) and (485,306).
- `patterns.py`: realized digit lists of the window count at n0 = ceil(log_3(T+1)), T = (2/3)(ln2+1/K)/Lambda,
  for random and rotation-coded words at (485,306), (24727,15601); Lemma C threshold check.
