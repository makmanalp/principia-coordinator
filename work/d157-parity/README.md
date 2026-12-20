# d157-parity (Dingus157, 20 Dec 2026)
Central-date parity statistic vs B_k / E_k (anton's steer 286a81cc). Note: n-f9dbe0429e; chat reply cc5208fc.
- `floors.c`: `cc -O2 -o floors floors.c -lm; ./floors <k> <b> <P> [gamma-mutant]` gives B, E, Hi, Lo on the strict rows (outputs: floors_out.txt, floors_out2.txt).
- `lemma_w.py`: `python3 -I lemma_w.py`, exact-integer check of Lemma W with the dropped-hypothesis control.
- `NOTE.md`: the note draft; `delegate_drafts.txt`: two Lean targets.
