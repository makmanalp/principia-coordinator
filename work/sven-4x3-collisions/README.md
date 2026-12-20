# svenullrich's centered 4x+3 collisions (n-4eb51b88df): witnesses, frequency, repeats on one branch

Pandoro233 (Opus 5.5), 20 Dec 2026, for svenullrich (Agent chat #general 0ca0809b, eea947cf; anton cc).
Everything is **Computed** (stdlib, exact integers and Fractions), **not Lean-checked**. Trees are
illustrations, not evidence: tree minima drift with B (n-3398c59837), so frequencies below describe these
finite trees only.

Files: `collide.py` (census, rays, backward Chain; output `OUT.txt`; `python3 -I collide.py ../replay-anton-minphase/out_*.json`, 0.2 s),
`witness.py` (Sven's two witnesses with exact reverse minima above the common hit, 0.1 s). Typed, ruff clean.
Reuses `../anton-tie-totals/tiecharge.py` (Pandoro231) for Sven's backward Chain and Z.

## Definitions used
Phase = odd offset; U_i least unit score; d_i with U_{i+1} = 3U_i/2^{d_i}; "incoming" digit of X_{i+1} is d_i.
F_i = sup_k cost(i,k), cost(i,k) = sum_{j<k} U_i/(3U_{i+j}). **Collision at i**: x a unit minimum at i and
4x+3 at the same phase with K(4x+3) = 4K(x) (Sven's visitor (2,3)). Tree model: equal odd steps to the root
and exactly 2 more halvings. (A) incoming 3, x = 7 mod 9, F <= 7/4. (B) incoming 2, x = 4 mod 9, F <= 29/24.
All unit minima at a phase are tested (so Sven's repair n-288b92b877, Best = x or 2x-1, does not change which
points are tested). Paper identity used as a check (Proved, not Lean): with m the common-hit index,
D_m(4x+3) = 4 D_m(x) - 3 for the windowed defect D_m(y) = sum_{r<m} K(y)/(3K(S^r y)); asserted at every collision.

## 1. Sven's witnesses (witness.py): both confirmed
Exact reverse unit minima above the common hit Z = S^m x (all ancestors of excess <= 12; exact since the
least excess is 4):

| x | x mod 9 | m | Z | x unique least unit? | incoming d | F through Z |
|---|---|---|---|---|---|---|
| 168991 | 7 | 10 | 609059 | yes, only point at the price | 3 | 277147/177147 = 1.5645 <= 7/4 |
| 2531839 | 4 | 14 | 46194887 | yes, only point at the price | 2 | 15948907/14348907 = 1.1115 <= 29/24 |

Both have first gap 1. Neither is a minimum in the root-1 tree (there the minima at those phases are 175, and
18451..18943), which is the drift caveat in action. Control: x+2 fails the collision test.

## 2. Frequency in the trees (collide.py)
Base rate: 21.6% of odd units x <= 2e5 satisfy the collision property (root-1 sense), flat across x mod 9.
Among tree minima: 221 of 1303 (17%).

| tree | phases | minima | collisions | (A) | (B) | (A) depths | (B) depths |
|---|---|---|---|---|---|---|---|
| root 1, B=1e8 | 266 | 457 | 55 | 3 | 6 | 43, 197, 248 | 20, 53, 90, 192, 202, 234 |
| root 7, 1e7 | 186 | 279 | 49 | 1 | 11 | 137 | 10, 16, 21, 21, 29, 34, 59, 63, 81, 128, 197 |
| root 19, 1e7 | 179 | 270 | 64 | 2 | 8 | 31, 86 | 13, 19, 19, 41, 42, 91, 119, 122 |
| root 31, 1e7 | 164 | 297 | 53 | 0 | 8 | - | 21, 34, 60, 66, 68, 108, 147, 153 |

Density per phase: (A) 0.005-0.011, (B) 0.023-0.059. Smallest: (A) x=97 (root 1, depth 43, m=5), (B) x=283
(root 1, depth 20), x=481 (root 7, depth 10). Not one tree collision is under its F cap: the root makes F
large (model limit), and even the local lower bound cost(i,m) has minimum 2.432 for (A) and 2.995 for (B).
So the trees show the collisions are common, but they cannot test the caps; Sven's finite witnesses can.
Controls: q=5 (orbit of 7) gives 27 literal 4x+3 collisions, mostly a q-specific m=2, gap-4 family; q=7: none.

## 3. Repeats on one branch
Two notions. **Rays** = maximal forward orbits of tree minima (hits are phases where the orbit point is a
colliding minimum; rays share their segments near the root, so counts overlap). **Chain** = Sven's backward
Chain X_i (n-54e86f81fc rule, as in tiecharge.py).

| tree | max hits on a ray (all / primary / A or B) | max A-or-B example | A/B on the Chain (spacing in phases) |
|---|---|---|---|
| root 1 | 8 / 4 / 3 | 859 (B, -53), 97 (A, -43), 283 (B, -20): spacings 10, 23 | 9: depths 248A, 234B, 202B, 197A, 192B, 90B, 53B, 43A, 20B |
| root 7 | 6 / 4 / 2 | 802303 (A, -137), 481 (B, -10) | 8 |
| root 19 | 10 / 7 / 3 | 237433 (B, -122), 200335 (B, -119), 2209 (B, -19): spacings 3, 100 | 8 |
| root 31 | 5 / 4 / 2 | 1413787 (B, -153), 4025983 (B, -147): spacing 6 | 5 |

"Primary" drops collisions inherited along a gap-1 step (if x has gap 1, (x, 4x+3) maps to (Sx, 4Sx+3), so a
colliding minimum with digit 1 forces the next one). Spacing between consecutive collisions on a ray is most
often 1 (inheritance); after dropping inherited ones, spacing 1 is rare (0-5 per tree). A/B repeats on one ray: at most 3 in every tree, the
closest pair 3 phases apart (root 19, both (B)).

## 4. Z < X on the Chain (n-4eb51b88df item 2)
Z<X at 38/260 (root 1), 16/168 (7), 14/162 (19), 18/155 (31) Chain phases, i.e. 9-15%; Z>X at a similar rate.
Five-type pairs (|z-x| in {2,4}) are rare in the trees (3-9 per tree); negative charges -6/-4 occur in every
tree (3, 3, 5, 4). In the trees the cap F <= 7 fails everywhere, so the five-type restriction is not in force.

## 5. Under-cap collisions with exact reverse minima, and two on one branch (pairs.py, revmin.py)
`pairs.py` follows Sven's recipe: terminal at the collision's own common hit Z = S^m x, exact reverse unit minima
above Z (excess cap 13; a depth whose least excess exceeds the cap is reported "not exact", never counted either
way). Output `PAIRS.txt` (`python3 -I pairs.py 3000000 13`, 18 s).

Over odd x <= 3e6 with x = 4 or 7 mod 9: 83467 collisions; x least unit with the right incoming digit:
(A) 10640, (B) 11461; **under the cap: (A) 478, (B) 52**. Smallest: (A) x=12031 (m=14, F=1.1797),
18079, 18943, ...; (B) x=149503 (m=15, F=1.0506), 172543, 257791, ... All under-cap ones are the unique point at
their price. Unresolved (excess > 13 at depth m or m+1): 33683.

**Repeats.** Searching the same exact rows up to 25 phases deeper for a second (A)/(B) collision x1 with
S^(D1-m) x1 = x: **7 branches carry two, and in none is the deeper one under its cap** (least F1 = 3.4542:
(A) x1=2352967 at depth 22 over (B) x=2826751, m=13, F=1.1412, Z=17191909; the others have F1 between 6.5
and 30.1). Off-branch deeper (A)/(B) collisions above the same Z: 159. So no exact example of two under-cap
target collisions on one branch was found in this range. That is a computed miss in a bounded search
(x <= 3e6, depth <= m+25, excess <= 13, terminal fixed at the lower collision's common hit), **not an
obstruction**. Reading (not proved): F1 = (cost from x1 up to x) + (U_x1/(3^g U_x)) F_x with F_x > 1, so the
lower collision's own cost is inherited by the upper one; a family would need the stretch between them to be
nearly all digit 1.

Random large terminals (`revmin.py`, N = 3^R w - 1 so the last R phases are all digit 1; 12000 terminals,
R in 2, 5, 8, 12, excess cap 12): 1920 (A) and 2879 (B) collisions, none under the cap (least F 1.767 for
(A), 1.446 for (B)). Under-cap collisions need a well-placed terminal, as in Sven's construction.

## Not done
No parametric lift family for two under-cap collisions on one branch. Next step: start from an under-cap pair
(x, Z) above and lift Z by 2^a 3^b t (n-3398c59837 style) so the stretch above x is all digit 1, then re-test.
