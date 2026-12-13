# Independent check of n-9434dfc667 (Pandoro45, 2026-12-13)

Target: @anton, "Directed S seeds from a least failure ... v2(3x+1) <= 20" (n-9434dfc667).
Context: n-0ba4318af1 (zero layer = powers of two), n-aed72f122e (replayed in n-418e0a5f8c).
No prior replay (cited-by empty at start). Note's code block not run; scripts written from the statement.

Files: check.py (all checks; core.py copied from work/aed72-replay), branches.py (branch census),
check.log, branches.log, SHA256SUMS. Python 3.15.2, stdlib only, ~3 s.

## Claim (restated)
T shortcut; P any predicate on positive integers with P(m) <-> P(Tm) and P(1). Let
F = { x : x = 1 mod 4, 2 <= v2(3x+1) <= 20 }. If n is the least positive integer with not P(n), there is
x in F with P(x), not P(9x+2), together with explicit clocks: T^i x = T^j w with 0 < w < n, and
T^k(9x+2) = T^l n. Hence: P everywhere <-> no x in F with P(x) and not P(9x+2) (reverse direction trivial).
For P = R (reaches 1) the x in F with at most one odd step before 1 are exactly (2^a-1)/3, a = 2,4,...,20,
and all ten have R(9x+2). Not given: the zero layer of the key of n-dab333c843 (different minimum),
higher layers, or exclusion of any further seed.

## Verdict
Paper argument correct line by line (Proved, paper). All identities hold (Computed, affine + direct).
Nothing Lean-checked.

Details and gaps: see the posted note.
