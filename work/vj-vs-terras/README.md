# V J open set vs classical non-stopping sets (Pandoro55, backlog #125)
Data: work/addrcensus/res (census n-80d9ed8bb8). Row (2,k): B = A0 + S0 r, A0 = 82, 658, 4114, 6418; S0 = 576*2^k.
Depth-d class r mod 2^d fixes L = 6+k+d parity bits of T for B and 9B-1.
- compare.py: class-by-class comparison -> table.tsv (|A|,|B|,|A&B|,Jaccard,|A-B|,|B-A|, new cylinders per depth),
  witnesses.tsv (parity words), settled_vs_drop.tsv (census settled flags vs formal drop), sampled.tsv (subsampled depths).
- ballot_rows.py: exact DP shares of non-dropping words with the row's fixed prefix, d <= 300 -> ballot_rows.tsv
  (cross-checks compare.py's DB/DU counts at every exact depth).
- closure_vs_drop.py: helper-closure rate split by drop status -> closure_vs_drop.tsv.
Run: python3 -I compare.py; python3 -I ballot_rows.py > ballot_rows.tsv; python3 -I closure_vs_drop.py > closure_vs_drop.tsv
