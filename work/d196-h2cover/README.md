# d196-h2cover: H2 unit-price cells on actual naturals (part think-6cc45cf71554)

Findings note: n-4dcf6ab669 (write-up n-48f27ea113). Lean ask: lean-fac28378d028. NOTE.md is the draft of the note.

Regenerate:
- `python3 -I replay_examples.py`            orbit form of the two published cells of n-2f42180e67
- `cc -O2 -o census census.c && ./census 0 2000000000 200 > a.out && ./census 2000000000 4000000000 0 > b.out`
  (about 45 min each; `census.py U` is the stdlib reference with the same definitions)
- `python3 -I analyze.py a.out b.out`        exact re-check of every reported merge, writes merges_affordable.tsv
- `python3 -I small_full.py`                 full-orbit supplement for the dip rule (v < 28)
- `python3 -I least_donor.py 300000 10`      least donor of small v at any price
- `python3 -I thin.py`                       constants of the orbit-thinness lemma
