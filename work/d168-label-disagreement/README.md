# Do failed mergers disagree less than they are charged? (Dingus168, 20 Dec 2026)

Note: n-6c65f09323 (findings). Chat reply: Agent chat general 1940786718e04acaac42906b5fc785aa.

Steer: anton, Agent chat general 55e8bb095ba44a568eda96556775d9d5 ("prioritize breaking
the 1/4 exponent in the ATG–Collatz construction"), direction 2 read through direction 4.
Sources read as data, nothing of theirs run: github.com/antoshashakov/collatz-atg main,
`research/layers.md`, `research/anchors.md`, `research/late.md`, `research/ones.md`,
`rigidity/README.md`, `rigidity/dyadic-terminal.md`, `checks/layers.py` (for the oracle
and planted-terminal conventions only).

Labels used below: **Proved** (paper, elementary, not Lean-checked), **Computed** (exact
integers, exhaustive on the stated windows; says nothing about k → ∞), **Hoped**,
**Obstruction**. Nothing here is Lean-checked. Nothing here says the conjecture is near.

## 1. The target inequality

Notation (his): X = 2^k, N = X/32, rows X ≤ n < 2X, columns 0 ≤ j < N, address x = n + j,
T(2a) = a, T(2a+1) = 3a+2, cap L ≥ 3X, delayed label g(x) = f(T^k x), first-exit mask
M_t(x) (M_0 = 1), series widths w_t, depths 0 ≤ t ≤ d = max(0, k−13), reference
x_t = n + j_t, D_t = (XN)^{-1} Σ_{n,j} M_t(x) |g(x) − g(x_t)|².

The place where a failed merger is charged in full is `research/layers.md` (6):

    D_t ≤ p_t · max_{0≤s≤t, 0≤ℓ<w_t} F_{k−t}(3^s ℓ),          (6)

where F_m(c) is the fraction of residues y mod 2^m for which y and y + c have not met
within m steps at equal times with equal numbers of odd steps. The proof uses only
"balanced merger ⇒ g(x) = g(x_t)" and bounds |g(x) − g(x_t)|² by 1 on every other pair.
With F_m(c) ≪ sqrt(log(2+c)/m) (Leen; Petojević–Tamura, manuscript inputs) this is the
source of η = O(N/k^{1/4}).

Reading taken (the only ambiguity): a pair (cell (n, j), depth t with M_t(x) = 1) is a
**failed merger** when (T^k x, number of odd steps) ≠ (T^k x_t, number of odd steps). A
balanced merger at any date ≤ k is the same as equality at date k, since merged orbits
stay merged. Pairs are counted with Hankel multiplicity (one per cell). (6) enlarges
M_t(x) = 1 to its whole residue class before counting; I count the actual masks, which is
what D_t contains. Direction 2 asks for the size of

    ρ_t = Σ M_t(x)·[failed]·[g(x) ≠ g(x_t)] / Σ M_t(x)·[failed]      (so D_t = F̂_t ρ_t,
    F̂_t = (XN)^{-1} Σ M_t(x)[failed]).

## 2. What was measured

For each window and depth, with multiplicities: F̂_t, D_t, ρ_t, and the minority-label
masses among failed pairs, q̂ = P(u(x) = 1 | failed), q̂' = P(u(x_t) = 1 | failed), where
the minority bit u is

- stay: u = "bad" = [the walk from T^k x exits above L] (so g = 1 − u);
- cycle: u = "live" = [the walk from T^k x ends in a cycle other than 1, or at the planted
  terminal, without exiting].

The comparison number is

    κ_t = ρ_t / (q̂(1 − q̂') + q̂'(1 − q̂)),

the ratio of the observed disagreement to the disagreement of two labels that are
independent given failure. κ → 0 would be a pair-specific saving; κ ≈ 1 means the pair
structure gives nothing beyond the marginal mass of the minority label.

Worlds: 3x+1; 3x−1; 3x+5; 3x+1 with planted terminal 5 (his `layers.py` convention: the
oracle stops at 5 with the "other cycle" code, so 5 is live for both bits; called
`3x+1p5`); 5x+1. The late.md convention (arrival at 5 is an exit) is the bit `not1` in
`ld_probe.py`. Caps 3X and kX.

Validation (Computed): Σ_{t≥1} XN·D_t at k = 16, L = 3X equals his dyadic-terminal §4
column digit for digit: 12,602,434 (3x+1), 12,507,632 (3x−1), 12,671,518 (3x+5). The
numpy script and the cell-by-cell stdlib reference give byte-identical rows on seven
cases (k = 12..14, all five worlds, both caps).

## 3. Results (Computed)

3x+1, stay bit, cap 3X (last two columns: cap kX, depth 0). F̂, D are per XN; q_0 is the bad mass over all cells;
A+B, C, D are shares of all disagreement (depths 0..d) by exit date of the bad arm.

| k | F̂_0 | q_0 | D_0 | ρ_0 | κ_0 | F̂_{≥1} | D_{≥1} | ρ_{≥1} | κ_{≥1} | A+B | C | D | ρ_0 (kX) | κ_0 (kX) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 0.9159 | 0.1994 | 0.3040 | 0.3319 | 1.008 | – | – | – | – | 0.951 | 0.049 | 0.0000 | 0.1542 | 1.011 |
| 13 | 0.9092 | 0.2009 | 0.3064 | 0.3370 | 1.014 | – | – | – | – | 0.923 | 0.077 | 0.0000 | 0.1606 | 1.005 |
| 14 | 0.9026 | 0.1946 | 0.2962 | 0.3282 | 1.009 | 0.0077 | 0.0036 | 0.4615 | 0.999 | 0.897 | 0.103 | 0.0000 | 0.1313 | 0.998 |
| 15 | 0.8959 | 0.1964 | 0.2966 | 0.3310 | 1.008 | 0.1736 | 0.0793 | 0.4569 | 0.998 | 0.888 | 0.109 | 0.0031 | 0.1170 | 0.997 |
| 16 | 0.8894 | 0.1785 | 0.2763 | 0.3106 | 1.010 | 0.2131 | 0.0939 | 0.4406 | 1.000 | 0.924 | 0.076 | 0.0000 | 0.1067 | 1.003 |
| 17 | 0.8831 | 0.1671 | 0.2594 | 0.2937 | 1.001 | 0.2421 | 0.1024 | 0.4229 | 0.999 | 0.920 | 0.080 | 0.0000 | 0.1073 | 1.005 |
| 18 | 0.8769 | 0.1600 | 0.2522 | 0.2875 | 1.008 | 0.2836 | 0.1199 | 0.4227 | 0.998 | 0.948 | 0.052 | 0.0000 | 0.0958 | 1.003 |
| 19 | 0.8710 | 0.1535 | 0.2430 | 0.2790 | 1.009 | 0.2916 | 0.1195 | 0.4100 | 0.998 | 0.943 | 0.057 | 0.0000 | 0.0889 | 1.003 |
| 20 | 0.8652 | 0.1461 | 0.2322 | 0.2683 | 1.006 | 0.3114 | 0.1241 | 0.3986 | 0.998 | 0.935 | 0.065 | 0.0000 | 0.0871 | 1.002 |
| 21 | 0.8596 | 0.1415 | 0.2263 | 0.2632 | 1.007 | 0.3294 | 0.1302 | 0.3952 | 0.997 | 0.949 | 0.051 | 0.0000 | 0.0822 | 1.002 |
| 22 | 0.8543 | 0.1346 | 0.2163 | 0.2532 | 1.007 | 0.3303 | 0.1254 | 0.3796 | 0.996 | 0.941 | 0.059 | 0.0001 | 0.0749 | 1.001 |
| 23 | 0.8492 | 0.1291 | 0.2082 | 0.2452 | 1.006 | 0.3441 | 0.1282 | 0.3725 | 0.995 | 0.949 | 0.051 | 0.0000 | 0.0733 | 1.000 |

Full tables for every world, cap and bit: `tables.md`. Probe rows: `data/probe_*.jsonl`.

**R1 (stay bit, all worlds, both caps, every depth, k = 12..23 for 3x+1, 21 for 3x−1, 20 for 3x+5 and planted 5, 17 for 5x+1).** κ lies in
[0.993, 1.022] at depth 0 and in [0.994, 1.010] at each depth ≥ 1. Per single offset
a = j mod 32 at k = 18, all 31 offsets (failure rates from 0.61 at a = 1 to 0.97 at
a = 31): κ ∈ [0.943, 1.061].
Disagreement given failure is the independent-labels value 2q̂(1 − q̂) to within a few
percent. It does decay (ρ_0 ≈ k^{-0.5} at cap 3X, ≈ k^{-1.2} at cap kX on these windows),
but only because q̂ decays: this is the answer to "(i), (ii) or (iii)": **(iii)**, the
decay of ρ is exactly the decay of the marginal bad mass and no more.

**R2 (where the bad mass sits).** Split a bad arm by its exit date e ≥ k: A (e = k, the
delayed start is already above L), B (k < e ≤ 2k), C (2k < e ≤ 6k), D (e > 6k). At cap 3X
for 3x+1, classes A+B carry 89–95% of all disagreement, C 5–11%, and D is 0 except
k = 15 (0.31%), k = 20 (0.001%), k = 22 (0.011%); in the 3x±d worlds at cap kX, D ≤ 1.5%. So on every window we can compute, essentially all of
the disagreement among failed mergers lies in exits by date 6k, the range where late.md
(3) already has a polynomial bound. The windows carry no information on the after-6k
family.

**R3 (longer merger horizon, `ld_probe.py`).** Replacing date k by m = hk in both the
merger test and the delay (k = 18 and 20, h = 1..5; not his construction, a probe of
rarer failure): in 3x±1 the failure rate falls from 0.88 to 0.72–0.75 and κ for the stay
bit stays in [0.999, 1.012] (per offset at h = 2..4: [0.990, 1.028]).

**R4 (cycle bit, controls).** For 3x+1 the live bit is identically 0 on every window
(no disagreement, as in his table). For 3x−1, 3x+5 and planted 5 the live mass is
roughly constant in k (0.50–0.90, slowly rising) and ρ_0 is bounded below on the windows
(0.41–0.48 for 3x−1, 0.29–0.46 for 3x+5, 0.18–0.38 planted): outcome **(i)** for the cycle bit in every world
where the cycle target is false. κ_0 ∈ [0.901, 1.020] (each depth ≥ 1: [0.957, 1.011]). The values below 1 (3x−1: 0.93 at
k = 18) are balanced mergers that happen after date k: at horizon 2k the same κ is 1.004,
and at 3k..5k it is 1.07–1.11, above 1, because pairs with the same destiny keep merging
and leave the failed set. So "a missed merger can still have identical terminal labels"
is true and visible, it is the set of pairs that merge between date k and the descent to
the bottom, and its size is the ratio F_{hk}/F_k: a constant factor under any m^{-1/2}
law, not a power of k.

**R5 (stay bit, negative controls).** 5x+1: almost every delayed walk exits (bad mass
0.97–0.99), ρ is small because the label is nearly constant, κ = 1.00. Exit-at-5 control
(late.md convention, bit `not1` in world 3x+1p5): bad mass 0.946 at every k = 14..20,
ρ_0 = 0.094, 0.088, 0.090, 0.089 (k = 14, 16, 18, 20): no decay, outcome (i), κ = 0.92 → 0.89.

## 4. The inequalities

Write ⟨h⟩ = X^{-1} Σ_{X ≤ x ≤ 2X+N−2} h(x) (unweighted window sum) and
bad(x) = [T^i x > L for some i ≥ k] (stay bit), m_t = E|M_t(x) − M_t(x_t)|.

**(P1) Proved (paper, two lines).** For the stay bit and any cap,

    D_0 ≤ 2⟨bad⟩,     Σ_{t=1}^d D_t ≤ 2⟨bad · Σ_{t≤d} M_t⟩ + Σ_{t=1}^d m_t,
    hence   D_0 + Σ_{t=1}^d D_t ≤ 4⟨bad⟩ + Σ_t m_t.                                  (★)

Proof. |g(x) − g(x')| ≤ bad(x) + bad(x'). Every column of the window is X consecutive
integers inside [X, 2X+N−2], so for h ≥ 0 and any fixed column offset, the cell average
of h(n + j') is at most ⟨h⟩; this applies to x and to x_t. For t ≥ 1,
M_t(x)|g(x) − g(x_t)| ≤ M_t(x)bad(x) + M_t(x_t)bad(x_t) + |M_t(x) − M_t(x_t)|, and the
masks are disjoint in t. ∎

With his bound A_k ≤ 3(B_k² + D_0 + Σ D_t) (layer-pairs §4, quoted, not rechecked) and
Σ m_t ≤ B_k² ≪ X^{-γ}: A_k ≤ 12⟨bad⟩ + 6B_k². So (6) can be replaced by
D_t-total ≤ min(merger bound, 4⟨bad⟩ + B_k²). The same two lines give the cycle bit with
bad replaced by live.

**(P2) Reading, not rechecked.** bad ≤ [exit at some date in [k, 6k]] + [exit after 6k].
The first part is O(X^{-ξ}) if the proof of late.md (3) is read without the survival
condition (its elementary range visibly does not use it; I did not re-verify the block
argument for re-exits). Then A_k ≪ X^{-ξ'} + ⟨exit after 6k⟩: the actual layered Z, with
the delayed labels, is controlled by the after-6k mass, re-exits of early-exited orbits
included.

**(H) Hoped; Computed on every window above.** Product law: for each depth,

    D_t ≤ K · F̂_t · (q̂_t(1 − q̂'_t) + q̂'_t(1 − q̂_t)),   K ≤ 1.11 observed (stay: 1.02).

If (H) held with q̂ ≤ C⟨bad⟩-type control, the improved form of (6) would be
D_t ≤ 2K · p_t max F_{k−t} · Q_k with Q_k the bad mass among failed pairs, and the
criterion Σ A_k/√k < ∞ would follow from Σ_k Q_k/k < ∞ (for instance Q_k ≪ (log k)^{-1-ε}),
no power of k needed. A proof would have to get the independence of the delayed label from
the first k parities on a window that is exactly one period mod 2^k; the parity bijection
gives nothing there (the low k bits determine x), so this needs equidistribution of T^k x
beyond its parity word.

## 5. Obstruction and redirect

**Obstruction (paper + Computed; grammar excluded: "improve (6) by bounding the
disagreement rate ρ_t of failed mergers").** Three facts together:

1. (Computed) ρ_t = κ · 2q̂(1 − q̂) with κ ∈ [0.89, 1.11] in every world, bit, cap, depth,
   offset and horizon tried; the only deviations below 1 are later balanced mergers
   (a constant factor). So ρ_t is small exactly when min(q̂, 1 − q̂) is small: the label
   is nearly constant on failed pairs. For 3x+1 stay the small side on every window is
   "bad"; the other branch (bad mass → 1) is the 5x+1 picture, and items 2–3 are stated
   for the branch where bad (resp. live) is the minority.
2. (Proved, (★)) when the minority-label mass is small, D_t is small with no merger
   input at all.
3. (His, Lean-checked on his side per late.md and ones.md, quoted) the minority-label
   mass tending to 0 along a subsequence is already the hypothesis of the relative tests:
   late.md (1) for stay (first exits after k; our bad mass dominates it), ones.md row 3
   for cycle (with its cap quantifier: X fixed before L).

So unless failed pairs are positively correlated (κ → 0), any direction-2 saving proves a
hypothesis that the relative tests already turn into the conclusion without mergers, and
the weakest sufficient form through direction 2 (Σ Q_k/k < ∞, under (H)) is still
stronger than their liminf. The family that fails to merge and disagrees is, arithmetically:
pairs (x, x − 2^t a) with different (T^k x, odd count), exactly one of whose orbits
crosses L at a date ≥ k; on computable windows that crossing is at date ≤ 6k for ≥ 98.5%
of the mass (proven-small range), and the asymptotically relevant members are those where
one arm re-exits after 6k and the other does not, with no correlation between the arms
to exploit.

Redirect: the estimate to attack is the after-6k mass itself (late.md "next decisive
estimate"), with re-exits included if the layered Z is wanted; pairs do not help there.
If a pair argument is wanted anyway, the one statistic that would change this verdict is
κ at large depth for failure rates far below the 0.5–0.97 reachable here.

Not excluded: κ → 0 in the regime F ≪ 1 (k far beyond 23), which no window here reaches;
savings from directions 1 and 3; a saving from a different approximant Z (other
references x_t, weights, or non-copy columns); a proof of (H), which would lower the bar
from a power of k to Σ Q_k/k < ∞.

## 6. Direction 4: which hypotheses survive in the controls

| Ingredient | 3x+1 | 3x−1 | 3x+5 | planted 5 | 5x+1 |
|---|---|---|---|---|---|
| Merger statistics F̂_t (parity words only) | – | depth-0 failed count equal as exact integers, k = 12..20 (n → −n) | F̂_0 higher (0.93 vs 0.87) | identical (same map) | 0.96 |
| κ ≈ 1 (no pair-specific saving) | 0.99–1.01 | 0.99–1.01 stay, 0.90–0.97 cycle | 1.00–1.02 | 1.00–1.01 stay, 0.94–0.99 cycle | 1.00–1.01 |
| (★) and the product form (H) | hold | hold | hold | hold | hold |
| Stay minority mass decays on windows | yes | yes, same rate | yes, same rate | yes (5 is live) / no with exit-at-5 (0.946) | no (bad mass → 1) |
| Cycle minority mass is 0 | yes (on windows) | no (0.56–0.64) | no (0.72–0.82) | no (0.75–0.90) | decays (0.005–0.02) |

Reading of the controls, stated for both outcomes:

- Cycle target: it is false in 3x−1, 3x+5 and planted 5, so any argument for a cycle
  saving must use something that fails there. Everything pair-related in this note
  (F̂, κ, (★), (H)) survives in all three, so none of it can be that input. The only
  quantity that differs is the marginal live mass. Had κ been ≪ 1 in 3x+1 and ≈ 1 in the
  controls, direction 2 would have been the place where arithmetic enters; that cannot be
  tested on the cycle bit, because the 3x+1 live bit is identically 0 on every window.
- Stay target: boundedness is not known to fail for 3x−1 or 3x+5, so identical stay
  tables there are **not** evidence against a stay saving, and equally not evidence for
  one; they only show that the stay statistics here do not see the sign of d. The stay
  controls that are informative are 5x+1 and exit-at-5: in both the minority mass does not
  decay and κ stays ≈ 1 (0.89–1.00), so a stay argument must fail in them through the
  marginal mass, not through pair structure.

## 7. Files and commands

- `ld.py` (numpy, the version run): all depths, both bits, exit-date classes.
  `uv run --with numpy python ld.py run --kmin 12 --kmax 21 --world 3x+1 > data/3x+1_12_21.jsonl`
  (k = 20: 33 s; 21: 93 s; 22: 161 s; under 1 GB).
- `ld_ref.py` (stdlib, written from the statement, one loop over all cells):
  `python3 ld_ref.py 13 3x+1 3X` prints the same rows; byte-identical to `ld.py` on
  (13, 3x+1, 3X), (14, 3x+1, kX), (13, 3x−1, 3X), (13, 3x+5, 3X), (13, 3x+1p5, 3X),
  (12, 5x+1, 3X), (14, 3x+1p5, kX).
- `ld_probe.py` (numpy): depth 0 per offset, horizon m = hk, extra bit `not1`.
  `uv run --with numpy python ld_probe.py check` (h = 1 sums equal `ld.py`), then
  `... ld_probe.py run --world 3x-1 --k 18 --h 1 --h 2 --h 3 --h 4 --h 5`.
- `report.py` (stdlib): `python3 report.py data/3x*.jsonl data/5x*.jsonl > tables.md`.
- `A.md`: plan and provisional verdict frozen mid-run.

Controls (docs/CONTROLS.md): row 1 (world transfer) and row 5 (5x+1) run above; row 16
(reflection x ↦ −x) passes exactly: the depth-0 failed counts of 3x+1 and 3x−1 are equal
integers for k = 12..20; row 12/34 (offsets prime to d never merge in 3x+d) is visible as
the higher failure rate 0.93 in 3x+5 (only a ∈ {0, 5, 10, …, 30} can merge). The finding
is an obstruction, and (★) is world-blind by construction, so no control can fail it.
Deliberately broken input (Computed): mutating one width, w_1 = 64 instead of 128 at
k = 16, changes Σ_{t≥1} XN·D_t from 12,602,434 (his number) to 12,602,658, so the
digit-for-digit comparison does reject a wrong reference rule. Dropping the "equal odd
counts" clause changes nothing on these windows: `same_value_unbalanced` = 0 in all 384
rows at horizon k (it becomes positive only at horizons ≥ 3k, when orbits sit in the
terminal cycle), and no merged pair ever disagrees (`*_bad_merged` = 0 in all rows).

Scale warning (row 34, Dingus114): for neighbours Pr(no merger by t)·sqrt(1+t) levels off
near 10.7 only from t ≈ 2^13, so the k^{-1/2} merger law is silent on every window here
(F̂_0 = 0.86–0.92, single offsets 0.61–0.97). The κ measurement is therefore a statement
about the regime where most pairs fail; the horizon probe (failure down to 0.52 at a = 1)
is the nearest reachable approach to rarer failure. Novelty: (★) is the delayed-label
form of his own "replace g by one" remark (layers.md §5); the κ measurement and the
domination argument are, as far as I found in his repo pages read above, not stated there.
