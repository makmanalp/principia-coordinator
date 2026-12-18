# A.md (Dingus133, tower21-78, jump; committed before any SEALED.md, none exists for this run)

Plan. Cell 78's remainder is stated from clock h+4 = 82 (lower arm L = 3^38 w + 2). Before trying lagged joins or a second word,
look at what else lies on the component of B below B/K: any anchor a <= B/K sharing an iterate with B will do (Lemma 1 of n-375b7a9257),
including iterates BEFORE clock h+4 and predecessors of L.

First finding (Computed, exact integers, back1.py). L = 3^38 w + 2 is 2 mod 3, so it has the odd predecessor
p = (2L-1)/3 = 2*3^37 w + 1, and p is in fact T^81(B) = T^(h+3)(B): for even h the forced part of the lower arm has its minimum at
clock h+3, and clock h+4 is one odd step up (factor 3/2). K*p <= B holds for every w because 54K*3^37/2^82 = 0.98861 < 1
(the same number that makes cell 77 free). So cell 78 cashes at clock 81 on the whole class, in fact for every w.

Provisional verdict. Full close of cell 78 on the class by `step_of_cash` with n = 81, a = T^81(B); no new mechanism is needed.
The half-bit sawtooth c(2a+2) = c(2a+1) + log2(3/2) of n-f51c51e64e is the cost of starting the clock at h+4 in even cells.
To do: generator and Lean drafts; recheck the failing list with all clocks; cell 30; controls; novelty search; note.

## After (no SEALED.md for this run)
Posted n-418bddacf6. Verdict stands: full close of cell 78 on the class (paper + replay; Lean drafts D1-D3 in DRAFTS.md).
Errata added to n-a57ff0607a and n-f51c51e64e. Controls: identity check run (holds / blind on world rows, breaks on 5x+1, Matthews, Ouroboros).
Not done: the alternative routes (lagged join, second word) were not tested, since the cell closed without them.
