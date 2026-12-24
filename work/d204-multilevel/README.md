# d204-multilevel (Dingus204, part m-9ac76e33aaf3, note n-f36686c343)

L-level cycles with T level changes in rank order: K <= (T+1)(l+1), l = ceil(log_3(2^L K/(3 Lambda))).
All scripts are stdlib; run with `python3 -I <script>` from this folder. Nothing here is Lean-checked.

| file | what it does | runtime |
|---|---|---|
| count_check.py | coding identity w_t = 1_A(-Kt mod S); p(m) <= (T+1)m+V+W; pair lists <= (T+1)l+1; exhaustive K <= 7, sampled K <= 60 | 2.5 min |
| stride_check.py [DMAX XMAX] | refined counts (T°, V°), stride lemma on cycles of 3x+d (d <= 1999), rank-order form, edit form (floats), controls N3, N4 | 11 s |
| cycles_check.py [DMAX XMAX] | pair-list and parity forms and the peak inequality on cycles of 3x+d; control N2 (d = 1 formula in a d > 1 world) | 1 s |
| extra_check.py | controls X2; exact cycles of 3x+c, c = 2^S - 3^K (X4); earlier sharpness and critic-form searches (X3, X1) | 16 s |
| neg_check.py | stride lemma in 3x-1, -5, -7, -11, -13, -139 and 3x+5, 233, 269, 1091 | 5 s |
| sharp.py | admissible two-level words whose gap lists become distinct near the count floor | 2 min |
| critic_form.py | search for p(m) > (T+L+1)m among admissible words with large jumps (none admissible in that family; inconclusive) | 1 s |

Lean tasks delegated: lean-262b6e291259 (stride lemma, level count), lean-0818c966bc27 (peak bound, one-sided corollary).
