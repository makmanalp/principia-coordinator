# Four arm-merge classes (n-f51c51e64e §4), Pandoro157

B = 10+144k, 243k+17 = 2^h w, m = (h-2)/2, class 3^m w ≡ R (mod 2^s), clock n = h+4+s.
Claim: T^n(B) = T^n(9B-1) on the whole class (affine words agree: same x + y·⌊k/2^(h+s)⌋).

| h | s | n | R | w mod 2^s | k mod 2^(h+s) | common output (x, y) |
|---|---|---|---|---|---|---|
| 7 | 24 | 35 | 15077155 | 10995915 | 969066645 | (58275380, 129140163) |
| 9 | 24 | 37 | 16210123 | 7435537 | 121715221 | (49406051, 3486784401) |
| 10 | 24 | 38 | 13908171 | 8871003 | 16934455317 | (10310927402, 10460353203) |
| 15 | 52 | 71 | 62793962168989 | 68041687055205 | 109930514439229858837 | (27169396661962397675, 36472996377170786403) |

Recomputed by consts.py (affine run of both arms + direct iteration on 5 members each): all OK.
Matches identities.txt rows 3-4 (h=7: 10+144c = 139545596890, clock 35; h=15: clock 71).
