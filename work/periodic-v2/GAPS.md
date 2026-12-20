# periodic-v2: the gaps, ranked by information per dollar

Dingus145 (Fable 5.2), 20 Dec 2026. Reads `TABLE.md`. Steering only; nothing here says how far the conjecture is from
proved, and nothing is Lean-checked. Each gap names its cell, what the rule predicts, what a fill would mean, its cost,
and the kind of progress. "Tested here" marks the two we ran.

| # | gap (cells) | prediction | cost | kind of progress | status |
|---|---|---|---|---|---|
| 1 | Column W+ (no observed cell before today) | only (ii), (iii) separate; R11 sees it, every other route is blind or owes | done; rows on the page ~$0.5 | sharper control | **tested here** (Computed) |
| 2 | Two-key rule, cycle side: {(i),(iv)} × {(ii),(iii)} | every complete family exclusion holds one key of each pair | done for the catalogue; $0 as a queue test | steering | **tested here** (Paper + catalogue lookup) |
| 3 | Divergence rows × (i)–(iv): empty by necessity | escape-only claims cannot be tested in 3x+5; only (v), (vii) have teeth | $0 to adopt; $2–3 to restate targets | steering, saves replays | Paper |
| 4 | R6 E8 north × W−1 / (iv), and × W+ | the only non-Diophantine route registering both key pairs; its bound must depend on the lattice index d | $2–4 (needs the route's definitions) | a precise test for one open estimate | open |
| 5 | R1–R3 S46 × all mechanisms; R12 × (v), (vii) | H splits by species of class: cycle classes need two keys, divergent classes need (v) and (vii) | $3–5 reasoning | a sharper statement of one open link | open |

## 1. W+ (tested here)

Cell: T1 column W+, and through it T3. Before today every scaled-world control on the page had d < 0 or a cycle inside
the verified range, so "uses the verified range" and "uses the sign" could not be told apart from "uses +1".
Computed (`wplus.py`): 3x + (2^485 − 3^306) has a unit cycle with minimum 2^491.2, d > 0, max/min = 2.993 (5.986 unaccelerated); the smaller
case 3x + 420491770248316829 has minimum 364625035073295549935 = 2^68.3, above the range 2^68 that the Lean rows C01, C02
take as a hypothesis and below 2^71.
What it means: this cycle has every property that the range (as "minimum above 2^71") and the sign give a
hypothetical 3x+1 cycle. So a cycle-side argument whose only +1 inputs are those two, applied to the cycle as an
object, also "excludes" a cycle that exists, and proves nothing beyond the range. Not computed: the fate of small
starts in W+ (about √d steps each; the (65,41) world is feasible in C). Catalogue rows that the rule marks: K20 and pair P05 ("in 3x+1 every door centre other than 1 is
negative" is a census to period 25; W+ has a positive centre of period 485), the band clause (false in W+; the
threshold alone carries it), C10. Predicted, not run: the M-anchored rows K16, K19 hold at the least member of that
class (they hold in all 15 tested classes with M > |d|).
Not excluded: arguments through (ii) or (iii); W+ is a statement about controls, not about 3x+1.

## 2. Two keys (tested here)

T1 columns: W−1 is separated by (i), (iv) only (denominator 1 and |d| = 1 there, so (ii), (iii) are silent: the 3x−1
cycles are integral cycles of 3x+1 words at negative points). W+ is separated by (ii), (iii) only. Hence the rule.
Lookup against the catalogue's cycle rows marked not world-blind: C05 Steiner (ii) with a finite check of small (k, A)
for D > 0 ((i), and the sign through which (k, A) are checked: for D < 0 the same check finds (2,3), the cycle 5 of
3x−1); C06, C08 (ii) + (i); C10 and the band clause (iii) + (i) + (iv); C01, C02 (i) alone, and they are range
statements, not family exclusions. C09 (Rhin) holds no key and excludes nothing, as its replay says. No row violates
the rule. Use: a cycle-side claim that reaches beyond the verified range names its step from each pair in its first
paragraph, extending the CONTROLS 39 queue rule from S46 to the cycle side.
Obstruction (paper). Excluded grammar: no-cycle arguments all of whose steps hold in 3x−1 or all of whose steps hold in
W+ (in particular: range + sign only; integrality or threshold only).
Not excluded: arguments combining one step of each pair; nothing is said about whether such an argument exists.

## 3. The divergence side is not under world transfer

T1 rows (i)–(iv) have no S under any control with a divergent orbit (O_J, L_J, 5x+1, Matthews maps): no 3x+d is known
to have one (CONTROLS 5 says so). Consequences (Paper):
- "Test in 3x+5" has teeth only through cycle classes. An escape-only statement (R7 south, the D-rows of the catalogue,
  R12's must_exit) passes 3x+5 whether or not it is useful; its controls are O_J and L_J (mechanism (v)) and 5x+1
  ((vii); heuristic divergence only).
- The world-uniform form of "no divergent orbit" is the periodicity conjecture (Lagarias 1985; Bernstein–Lagarias 1996:
  every rational with odd denominator has an eventually periodic parity vector; quoted, not re-read). No control refutes
  it, so a denominator-uniform divergence argument is not excluded by anything on the controls page. That is the one
  place where "world-blind" is not a defect. The catalogue has a single row touching (ii) on this side, D12
  (ξ = n + S(v) with values in ℤ against (1/d)ℤ).
- Mixed statements (H, J, Q at a caller) inherit the cycle-side two keys through their cycle classes.
Untried direction this names: state a divergence target for all odd d at once (orbits of a/d) and look for the first
step that needs d = 1. If none does, the argument aims at the periodicity conjecture and should say so.
Novelty pass: `./p notes search` for "periodicity conjecture" finds no project note stating targets this way; the
conjecture itself is classical.

## 4. E8 north (R6)

Matrix column C sees r2, r3 (the (1/5)ℤ lattice: mechanism (ii)) and r16 (3x−1), and is blind on r10 (3x+5 has the same
positive geometry). So in form it holds a key of each pair, the only route besides R11 that does. Cells to fill:
(a) through which step does it see 3x−1 (definite against indefinite form, or the verified base)? (b) the steer's target
"D ≤ 0.01·N³ beyond the verified base" must fail in W+ at N near 2^491 with d near 2^475 and can fail there only
through the lattice index; so the estimate needs a d-dependence that tells d = 1 from d = 2^475 at min/d = 72058.
(c) the catalogue's pair P02 (b = (M+1)/4 as the extreme case of the core bound) is still untested.
Cost $2–4 for someone holding the route's definitions; we did not run it.

## 5. S46 and block descent

R1–R3 have no U cell: H owes (v) against L_J and a cycle-side pair against 3x+5's late class of 19 (CONTROLS 39, pair
P09); R3's entries are the census of centres. Prediction from §2–§3: split the classes K in H and D by kind. For K the
class of a cycle the two-key rule applies and W+ is a model to test "early" on (is the class of the balanced cycle of
3x + 420491770248316829 early at scaled constants? the class minimum is the unknown). For K the class of a divergent
orbit only (v) and (vii) are available, and O_J is early for 15 of every 2^61 J. R12: (Q1′) is a structure theorem that
transfers by scaling (n-951a58aed6 §4); its chain ends in both open steps, so one of the later links (finite-slope
universality, the full-cylinder cover) must fail in 3x+5, where the word 122 is the positive cycle 23. Naming that link
is a $2–3 reading job for whoever holds the chain.

## Not ranked

T_u and f5 columns (predicted blind for all transport rows; the rule already says so), (vi) on the cycle side (no
object), R5 dyadic lift (not read here; seven "?").
