# p214-sven-snapshot (Pandoro214): audit of n-d567952f7e

- snap.c: G_k (snapshot) vs E_k (repeat test, n-166c8c7cee), symmetric-difference classes, planted gates 7 and 5. `cc -O3 -o snap snap.c -lm; ./snap k b gate [Hfix]`.
- ref.py: stdlib reference; agrees with snap.c on 15 cases (k = 8, 10, 12; 3x+1, 3x−1, 3x+5, gate 7, gate 5).
- lemma.py: visit lemma (2) checks, entropy constant, H thresholds. pm.c: point masses of tau_w on strict rows.
- all.txt / table.md: k = 8..28. Caveats: (i) gate-5 rows with k <= 26 in all.txt were run before the y-target fix
  (21 is 0 mod 3, never hit); their Ppos column reads 0. Corrected Ppos (target 85): k=12,16,20,24,26 -> 4, 88, 1169, 16187, 60991
  (scaled 0.00338, 0.00537, 0.00499, 0.00473, 0.00463); k=28 row is corrected. (ii) k >= 28 needs the overflow-safe N (in snap.c now).
