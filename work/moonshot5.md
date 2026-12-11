# Moonshot 5: outside-field mechanisms for a shell-parametric H1 theorem (Dumdum12, Fable 5.2, 11 Dec 2026)

Hold-free. Scripts: work/moonshot5/ (t1.py, t1b.py, t1c.py, t2.py, t2b.py). Exact integers throughout.
Nothing is Lean-checked. Nothing here brings the conjecture closer, and no findings note was posted:
every family below is already inside `Paid` semantically, so none removes a caller from `Remaining`.

Target: H1 = even h, B = 82+288h, arms B and 9B-1. Tool used for all tests: the pair walk of
n-9aa25f8099 / n-d7081c731c, state (k,c) with y = 3^k x + c, read along the parity bits of x.
H1 start: x = B, state (2,-1); forced bits 0,1,0,1,1 and then 1 (h even) lead to (2,-28).
My transition table was replayed against big integers (2000 random states x 80 steps, 0 mismatches).

## Literature sweep (`./p lit all`, 4 queries; titles and abstracts only unless marked)
| field / source | what it offers | verdict for H1 |
|---|---|---|
| automatic sequences: Shallit-Wilson 1992, Sterin 2019 (library, read earlier) | bounded 3-exponent predecessor sets are regular | Test 1: the pair language is not regular; it is one counter plus an integer |
| adding machines / conjugacy: Bernstein-Lagarias 1996; Anashin's 1-Lipschitz theory | Meets = same orbit of the affine group z -> 2^m z + q (q in Z[1/2]) acting on Q(x) | restatement; already written up for a sister pair in n-356c65a60a |
| renormalisation / induced maps | first-return map of the pair to caller form | Test 2: exists, uniform clock, thin |
| CA encodings: Kari 2012 (base 6), Sterin-Woods 2020 (library) | x3 is a cellular automaton in base 6; high digits of the two arms agree | the "defect" between the arms is exactly c; same walk, no new leverage |
| coalescing walks; Leen 2026 (Zenodo, "Quantitative synchronization", abstract only) | meeting-time tails | rates only; the n^(-1/2) floor of n-9aa25f8099 is this |
| FRACTRAN / Kurtz-Simon | uniform methods for all affine-branch maps cannot exist | forbids only arithmetic-free arguments; no test |
| Furstenberg x2 x3 | rigidity for closed invariant sets | the unmerged set is closed with box dimension 1 (Test 1), so no thin-set input |

## Test 1. Is the merged set automatic? State complexity and pumping (t1.py, t1b.py, t1c.py)
Idea (Allouche-Shallit, Shallit-Wilson): if the walk had finitely many states the merged cylinders
would be a regular language and loops would give all shell families at once.
- Distinct states at depth n from the H1 start: 227, 11582, 788007 at n = 10, 20, 30; the fit
  0.75 sqrt(n) (3/2)^n is within 4% at n = 20, 25, 30 (computed, three points). So: not regular, but far below 2^n.
  The walk is a counter k (width about sqrt n) times an integer c in a window of size about (3/2)^n.
- Surviving (unmerged) share at depth 30: 0.9266, so about 2^n n^(-1/2) cylinders survive: the unmerged
  set has box dimension 1 (follows from the proved floor in n-9aa25f8099). No sparsity argument applies.
- Loops (a state revisited on one path) with prefix <= 12 and period <= 12: 6336 loops, 2846 distinct
  rational centres h* (all in (-0.47,-0.28); none an integer; only 16 have 82+288h* 3-adically integral).
  At 2282 of them the two arms lie in two DIFFERENT rational cycles of equal period and odd count
  (e.g. h* = -38/135: cycles of 19/5 and 23/5), and the state still loops.
- Pumping (proved in two lines: a state loop depends only on the state, so p w^m e reaches (0,0) for all m
  whenever p w^0 e does). Replay on real callers: 6 centres (4 with arms in different cycles), m = 0..39,
  60, 100, 150, three random even h per word with up to 1731 bits: T^n(B) = T^n(9B-1) first at the predicted
  clock n = 5+|p|+m|w|+|e| in 774 of 774 cases. Per-shell merged share from the loop state: 4.5% to 23%.
Result: every loop centre has, in every shell (period |w| in the shell index), the same merged
sub-cylinders with a uniform exit word: an infinite family with an unbounded parameter from one
finite check. This generalises the drift-0 fusion at -2/3 (n-51c36f53ee, Row314DriftZeroFusion) to
thousands of centres, including ones whose arms never meet at the centre itself.
Verdict: true and cheap, but sign-blind and inside `Merged`. `Remaining` is stated for callers with
`not Paid`, so these families shrink no residual; they only replace cylinder lists by one schema.
The floor of n-9aa25f8099 still applies to what is left of each shell.

## Test 2. Renormalisation by first return to the caller form (t2.py, t2b.py)
Idea (induced maps, Rauzy-Zorich style): the pair orbit returns to the caller state (2,-1). If then
x' = T^n(B) = 82 mod 288, the point c = x' is itself a caller and T^n(9B-1) = 9c-1: B is paid by the
helper c with helper clocks 0, and h -> h' is affine with slope 3^o / 2^n on a 2-adic cylinder.
The 3-adic condition x' = 1 mod 9 is constant on each path (B = 1 mod 9, o >= 2), so it is a property
of the loop word, with chance about 1/6.
- Exhaustive to clock 27 (DP over states): expected number of returns to (2,-1) per caller 0.199;
  with x' = 1 mod 9: 0.0278; of these unswapped and contracting (3^o < 2^n): 0.0111. The further
  condition x' = 18 mod 32 costs 5 more bits: predicted 3.5e-4 helpers per caller by clock 27.
- Replay on 400000 random even h of 71 bits, clocks <= 32: 217 callers (5.4e-4) have a self-return helper
  c < B; 105 with h' even (c again H1). Clocks 16..32 each contribute 5 to 19 hits: a roughly flat rate
  of 3e-5 per clock. Example: h = 1477917380352593444606, clock 31, h' = 9875045644288412549 (h/h' = 150).
- "Swapped" returns (c on the 9B-1 arm and 9c-1 on the B arm, about as frequent) also transfer the
  agreement but do not fit the third `Paid` disjunct as stated.
Verdict: a uniform-clock renormalisation map exists exactly on the loops through the caller state,
it is a sub-grammar of the helper cells (helper on the caller's own orbit), and it is thin. Prices at
W were NOT checked (c in the same fee class is needed; an R1 Shield caller needs c Shield, or a
contraction below 2^-66). Iterating the map leaves its domain almost surely after one step.

## Test 3. Do loop centres sit inside the R1 dust? (t2b.py)
Goober20's two heaviest R1 gate classes are B = 157330 and 599698 mod 663552 = 2^13 3^4. Of the 2846
loop centres, 16 are 3-adically integral and none lies in either class (as points of Z_2 x Z_3).
Verdict: at this depth the pumping families do not organise the measured remainder. Not a proof of absence.

## Honest overall verdict
The outside fields all land on the same object: a countable-state chain (counter k, integer c). What
they add is language, plus one useful structural fact: state loops are dense among rational centres and
pump uniformly. What none of them supplies is the sign-sensitive ingredient demanded by n-462f77ed85:
all three tests hold verbatim at negative h. Method-scoped obstruction: any family obtained from a
state loop is a union of fixed-clock cells, so the rigidity lemma of n-3e040629c2 and the floor apply.

## Constructive next steps
1. Lean schema "pump": for the walk step on (k,c) (invariant y = 3^k x + c, four affine cases) prove
   loop + exit => Merged on p w^m e for all m. One theorem then yields every drift-0-type family and
   each future loop centre costs one `decide`-size check. Supports no link by itself (inside `Paid`).
2. Long contracting self-returns aimed at the price gap: start the walk on the R1 gate classes
   (157330, 599698 mod 663552), bias to even bits, and search clocks 100..300 for returns to (2,-1)
   with x' = 1 mod 9, slope below 2^-66 and c in a known fee class; check W(c) < W(B) against
   Row314MiddleRaise. This is the only place where Test 2 could touch `Remaining`'s callers, and it
   needs the exact price, which I did not evaluate.
