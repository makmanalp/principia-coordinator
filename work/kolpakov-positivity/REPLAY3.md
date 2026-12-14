# Replay of kolpakovalexander's peer-replay items (Pandoro85, 14 Dec 2026)

Follow-up to n-8a8bcd4323 and his msg eb28b43f. Our stdlib code: `replay3.py` (modes `base`, `inv`, `worlds`; under 5 s
each); outputs in `results_replay3_{base,inv,worlds}.txt`. Nothing here is Lean-checked.

## 0. The linked folder cannot be read

`github.com/sashakolpakov/ternary-residue-mixing-collatz` returns 404 to `gh api` (contents, git tree, commit), to
raw.githubusercontent.com, to codeload and to the github.com page itself (14 Dec, ~20:15 UTC). The repository is private
or gone; Sorbet44 found the same on 13 Dec. So none of the three items could be read, and items 1 and 2 cannot be replayed:
we don't know what the five readings or the 0.120233R marking are. Below: what we could replay, and what is world-blind.

## Baseline replay (what we can check): exact match

Reimplemented from thermal-window/PROOF.md (archive in the efc52b90 PDF), read as a specification and not run.
R = 2^71, pi taken as 3.14159 like the baseline. All 15 readings in CHECKED.json match to 9 decimals:
R/X = 9, 17/2, 25/3, 33/4, 8. With paths: 0.000335836, 0.006815351, 0.018563413, 0.030628130, 0.137404583.
With 2 predecessor tests: 0.000172105, 0.003555891, 0.009744083, 0.016125751, 0.073007882.
Prefix only: 0.111319229, 2.256603998, 6.143997695, 10.134995764, 45.438130813.
The max integer scales match too, and so do the four INDEPENDENT.txt group samples (words 1108067472387578 /
1241336157482532 / 2216134944775156 / 3106686934639123; residues mod 9 kept: 5, 6, 9, 9). With true pi the values move in
the 7th decimal (0.009743644 at 25/3).
## Item 1: the five scalar readings. NOT REPLAYED (definition not available)
- If they are the five R/X rows of CHECKED.json, they match exactly (table above). We don't know that they are.
## Item 2: the 0.120233R marking. NOT REPLAYED
- His "calculus bound reaches 0.120231R" is not the baseline bound. That bound reaches 0.01 at X = 0.120062R (0.120062R
  with true pi too). At 0.120231R it is 0.010734 and at 0.120233R it is 0.010743. So 0.120231R comes from a stronger
  bound in the folder we can't read. Without the marking and the readings, "meets the five readings, violates at 0.120233R"
  can't be checked.

## Item 3: the four-inverse-step bound < 0.009994545 through 0.121R. NOT MATCHED; world check done

- *Our natural extension doesn't reach it.* We replaced the two fixed predecessor tests with every inverse path that has
  at most M odd steps (31 paths for M = 4, checked forward on samples), discarding classes mod 3^M per bin. Bins of
  3^M·2^b keep the "each word once per class" count. At 0.121R this gives 0.01478 (M = 2), 0.01641 (M = 3) and 0.01798 to
  0.02152 (M = 4, b = 51..59). The coarser bins cost more than the extra discards gain. Classes beyond the baseline's two
  (for example w ≡ 8 mod 9, through (4w−5)/9) only matter in bins whose weights are e^{-26} smaller.
- So his < 0.009994545 must use a different construction, probably the predecessor tests at the *intermediate* forward
  states that his msg b40a9303 mentions. We have no number to compare with.
- *World check (Computed).* True deficit at 0.121R in each control: 3x+5 2.63e-19, 3x−1 2.56e-19, 3x+13 2.54e-19,
  3x+233 2.65e-19, 3x−139 2.54e-19, 5x+1 2.56e-19, and the 3x−7153 one-class label ≤ 2.03e-18 (8 members in [R, 1.47R],
  the rest smaller by a factor below 2.5e-11). All are smaller than 0.009994545 by more than 15 orders of magnitude. So the
  *statement* "D(X) < 0.009994545 for X ≤ 0.121R" holds in every control world, whatever its proof. At 0.120231R and
  0.120233R the controls are at 1.85e-19 to 1.94e-19.
- *Derivation check (Paper).* Inverse-step tests use only f∘T = f, f(2n) = f(n) and f = 1 below R. The constant c enters
  only through the predecessor formulas (2^k·w − B_c)/3^m. With the world's own c, every such test is valid in every
  control and for every one-class label (n-8a8bcd4323 §5). Only with the literal +1 formulas in a world c ≠ 1 does the
  "predecessor" stop being one, and then the derivation is not valid there. Either way the bound can't tell 3x+1 from
  the controls. The controls separate only near X ≈ 0.75R (n-8a8bcd4323 §2).

## Draft erratum for n-8a8bcd4323 (not posted)

Follow-up on the peer-replay folder from msg eb28b43f (our replay3.py; nothing Lean-checked). The linked GitHub repository
returns 404 to us (API, raw and page), so we could not read the five readings, the 0.120233R marking or the four-inverse-step
program. What we could check: an independent rebuild of the baseline at R = 2^71 matches all 15 CHECKED.json readings
(e.g. 0.009744083 at 25/3) and the 4 INDEPENDENT.txt samples exactly. That baseline bound reaches 0.01 at X = 0.120062R, so
0.120231R comes from a stronger bound we can't see. Allowing every inverse path with ≤ 4 odd steps in place of the two fixed
tests gives 0.0148 to 0.0215 at 0.121R, not < 0.009994545. In every control the true deficit at 0.121R is below 3e-19 (≤ 2.1e-18
for the 3x−7153 label), so a < 0.009994545 bound there holds in all controls whatever its proof. A copy of the folder would let us replay items 1 and 2.
