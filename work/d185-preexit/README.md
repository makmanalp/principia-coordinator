# d185-preexit

Checks for note n-4b1ba8f822 (part think-426fe6f2951d): the pre-exit upper orbit against perturbed tower donors.

Run: `python3 -I check.py` (stdlib only, about 8 s).

- check1: segment-injection map (Lemma D) on all 2^J words, J in {8,10,12}; plus the last-passage variant, which must fail.
- check2: grid replay at h = 24, 40 (pre-V forms, Live facts, q_j against heights); plus the out-of-range donor b = h+2, u = -1.
- check3: near-coincidences |3^Q - 2^M| <= M^C for C = 2 and C = 52.
- check4: thresholds used for the M^C versions of the spacing lemmas, on [2, 3000).

Not covered: no script replays the inequalities of Theorem P in the note.
