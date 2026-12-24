# p381-septuple: m(B_k) = 7 for the septuple chain, k <= 50 (Pandoro381, 24 Dec)

Part think-405445162425. B_k = 3^(k+1)*8606749521 - 2^(33+k); m = number of canonical words
(strictly increasing, head >= 2, BOf(empty) = -1, BOf(w++[q]) = 3 BOf(w) + 2^q) with BOf = B_k.
All scripts are stdlib Python 3, exact integers.

- `pruned.py K0 K1`: exact m(B_k) with a sound prune (theta monotone, offset floor 22, maxlen of
  constant-offset stretches). `python3 -I pruned.py 0 50` gives 7 = {32+k: 3, 34+k: 4} for every k <= 50
  (about 3 min; k = 51 hits a 3 GB memory cap).
- `layered.py K0 K1`: the same count without the prune (cross-check, k <= 45, about 70 s).
- `mcount.py`, `search.py`: plain memoised recursion (k <= 41) and depth statistics.
- `regime.py`, `regime2.py`, `null.py`: end-of-regime survivors (after k+1 removals, value X - C/2,
  independent of k) and the residue-preserving null model.
- Controls: m_lt reproduces m = 5, 6, 6 at 67195015, 1097684489, 4324113799 and gives 0 at B_0 + 6.
