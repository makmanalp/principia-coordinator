# Remaining delayed-label mass between two small components (Pandoro256, 20–21 Dec 2026)

Part m-0f30e2025ed8 (anton's steer, Agent chat general 55e8bb095ba44a568eda96556775d9d5;
setting of n-0003eeabed and n-2fcc989424; our direction-2 run n-6c65f09323,
work/d168-label-disagreement/). Labels: **Proved** (paper, elementary, not Lean-checked),
**Computed** (exact integers, exhaustive on the stated windows, says nothing about
k → ∞), **Hoped**. Nothing here is Lean-checked. Nothing here says the conjecture is near.

## Reading taken

From n-0003eeabed: X = 2^k, N = X/32, caps L ≥ 3X, shortcut T(2a) = a, T(odd x) = (qx + c)/2
(3x+1: T(2a+1) = 3a+2), depths 0..d = k−13, widths w_t and references x_t of layers.md, true masks
M_t (M_0 = 1), multiplicity one per cell (n, j). **Components**: the connected components
of the graph on [1, L] with one undirected edge y — T(y) whenever y ≤ L and T(y) ≤ L; in
the planted world the edge out of 5 is deleted; each y > L is a singleton. a(y) = least
member of the component of y. Each component is the basin (inside [1, L]) of exactly one
terminal: a cycle in [1, L], the plant, or an exit root r ≤ L with T(r) > L. Labels are
constant on components. **Remaining mass** at cutoff B for a label bit u:

    R_u(B) = (XN)^{-1} Σ_t Σ_cells M_t(x) [u(T^k x) ≠ u(T^k x_t)] [a(T^k x) ≤ B] [a(T^k x_t) ≤ B],

i.e. D^{≤B} of n-0003eeabed (4) for a 0/1 label. Bits: stay = [walk exits above L];
cyc = [ends in a cycle other than the one through 1, or at the plant]; not1 = [does not
reach 1 inside [1, L]] (late.md convention: arrival at the plant counts as an exit).
(log k)^20 ≥ 8·10^7 > L at these k (vacuous: every component counts), so fixed cutoffs
B = 16, 256, k², k³ (k^ξ for ξ = 2, 3) are used instead.

Validation (Computed): Σ_t full disagreement counts equal d168's `stay_dis` exactly
(3x+1, k = 12, 13, both caps: 159380, 74060, 642561, 306135). The stdlib reference
`rm_ref.py` (components by union-find over [1, L], independent of rm.py's terminal ids)
gives identical full counts and identical (a, b) splits on 18 rows: (12, 3x+1, 3X),
(13, 3x+1p5, 3X), (12, 3x+5, kX), (13, 3x−1, 3X), (14, 3x+1p5, kX), (14, 3x+5, 3X), three
bits each. Broken input: keeping the edge out of the plant (`rm_ref.py` with `y != plant`
dropped) at (12, 3x+1p5, 3X) puts 31,564 disagreeing cells into pairs with a = b = 1, i.e.
labels are no longer constant on components; the check flags this, the correct run has 0.
erichou's warning (21 vs 85): our planted control uses the single target 5 only, no 21.

## 1. First test (Computed, k = 12..22; 5x+1 k = 12..17)

Full tables: `tables.md` (every world, cap, bit, k). R(B) per XN, summed over depths.

| world, cap, bit | k | R(16) | R(256) | R(k²) | R(k³) | √k·R(k³) | top pairs (a,b): share of R(k³) |
|---|---:|---:|---:|---:|---:|---:|---|
| 3x+1, 3X, cyc | 12–22 | 0 | 0 | 0 | 0 | 0 | – |
| 3x+1, 3X, stay (= not1) | 12 | 0 | 0 | 0 | 0.0803 | 0.278 | (1,447) .26, (1,703) .16 |
| | 16 | 0 | 0 | 0 | 0.0180 | 0.072 | (1,1819) .52, (1,3943) .17 |
| | 20 | 0 | 0 | 0 | 0.0061 | 0.027 | (1,4255) .59, (1,4591) .41 |
| | 21 | 0 | 0 | 0 | 0 | 0 | – |
| | 22 | 0 | 0 | 0 | 0.0009 | 0.004 | (1,9663) 1.00 |
| 3x+1, kX, stay | 12 / ≥16 | 0 | 0 | 0 | 0.0458 / 0 | 0.159 / 0 | (1,703) .62 |
| planted 5, 3X, cyc | 12 | 0.0602 | 0.0602 | 0.0602 | 0.1345 | 0.466 | (1,3) .45, (3,447) .12 |
| | 16 | 0.0734 | 0.0734 | 0.0734 | 0.0906 | 0.362 | (1,3) .81 |
| | 22 | 0.0825 | 0.0825 | 0.0825 | 0.0833 | 0.391 | (1,3) .99 |
| planted 5, kX, cyc | 22 | 0.0808 | 0.0808 | 0.0808 | 0.0808 | 0.379 | (1,3) 1.00 |
| planted 5, 3X, not1 (late.md) | 22 | 0.0825 | 0.0825 | 0.0825 | 0.0826 | 0.388 | (1,3) 1.00 |
| planted 5, 3X, stay | 12–22 | identical to 3x+1 stay, with (3, m) and (1, m) in place of (1, m) |
| 3x+5, 3X, cyc | 22 | 0.1675 | 0.2059 | 0.2059 | 0.2104 | 0.987 | (1,3) .55, (1,5) .24, (1,23) .10 |
| 3x+5, 3X, stay | 22 | 0 | 0 | 0 | 0.0052 | 0.025 | (3,2043) .41 |
| 3x−1, 3X, cyc | 22 | 0.1463 | 0.3114 | 0.3114 | 0.3114 | 1.460 | (1,17) .53, (1,5) .47 |
| 3x−1, 3X, stay | 22 | 0 | 0 | 0 | 0 | 0 | – |
| 5x+1, 3X, stay | 17 | 0.0001 | 0.0009 | 0.0010 | 0.0028 | 0.012 | 443 components ≤ k³, none above .06 |

(Least members: the planted component of 5 has a = 3 since T(3) = 5; in 3x+5 the
components with a = 3, 5, 23 are basins of its cycles; in 3x−1, a = 5 and 17 are its
cycles.)

Readings of the table, both directions stated with the same bar:

- **3x+1, cycle bit:** R ≡ 0 at every cutoff, cap and k (the live bit is identically 0).
- **3x+1, stay bit:** R(16) = R(256) = R(k²) = 0 on every window. All of R(k³) comes from
  pairs (1, m) where m ≤ k³ is a start whose shortcut orbit exceeds L before reaching 1
  (peaks: 447 → 19,682; 703 → 125,252; 1819 → 638,468; 4255 → 3,405,068; 4591 →
  4,076,810; 9663 > 3·2^22). Each such component leaves exactly when L passes its peak.
- **Per-component mass does not decay with k** (Computed, 3x+1 stay): m × (disagreement
  mass of the pair (1, m)) per XN is 9.0, 11.0, 13.8, 15.4 for m = 703 at k = 12..15 (3X),
  16.8–17.0 for 1819 (k = 16, 17), 15.2, 15.4, 15.4 for 4255 and 11.5, 11.4, 11.4 for 4591
  (k = 18, 19, 20); range over all components 2–21. A small exit component carries ≈ c/m
  with c of order 10, independent of k, as long as it exists.
- **Planted 5 and the genuine controls:** the pair (1, 3) alone carries 0.060 → 0.083 of XN
  (3X, rising with k), (1, 3), (1, 5), (1, 23) carry 0.21 in 3x+5, (1, 5), (1, 17) carry
  0.31 in 3x−1. √k·R rises with k in all three: no decay at any cutoff.

## 2. What bounds the remaining mass in 3x+1, and what the planted 5 adds

**(P1) Proved (paper, one line).** For any world, cap L, cutoff B and bit u: if u takes one
value on every component of [1, L] with least member ≤ B, then R_u(B) = 0. (Labels are
constant on components; a disagreeing pair needs two components with different labels.)

For 3x+1 the components with least member ≤ B are: the component of 1, plus one component
for each terminal reached, inside [1, L], by some z ≤ B other than the cycle {1, 2}: an
exit root (z's orbit passes L before reaching 1) or a nontrivial cycle. So, with

    E_cyc(B, L): no z ≤ B enters a cycle other than {1, 2} without exceeding L,
    E_stay(B, L): every z ≤ B enters a cycle without exceeding L (peak_T(z) ≤ L),

**(P2) Proved.** E_cyc(B, L) ⇒ R_cyc(B) = 0; E_stay(B, L) ⇒ R_stay(B) = 0; both together
(i.e. every z ≤ B reaches 1 inside [1, L]) ⇒ R_u(B) = 0 for every label u.

**(P3) Proved (paper), what these are equivalent to for all large k.** Let B_k → ∞ and
L_k nondecreasing, L_k ≥ 3·2^k.
- "E_cyc(B_k, L_k) for all large k" ⟺ noNontrivialCycle. (⇐ trivial. ⇒ if a nontrivial
  cycle with least element m and largest M exists, z = m violates E_cyc once B_k ≥ m and
  L_k ≥ M.)
- "E_stay(B_k, L_k) for all large k" ⟺ every orbit is bounded and peak(z) ≤ L_{κ(z)},
  κ(z) = least such k with B_k ≥ z. For B_k = (log k)^20 that is noDivergentOrbit plus
  peak(z) ≤ 3·2^{exp(z^{1/20})} for large z; it implies noDivergentOrbit.

So the separating fact the part asked for exists, it is false in the planted world for
every B ≥ 3 (z = 3 enters the plant), and it is the open step itself restricted to
[1, B_k]: as an input to the criterion Σ_k D^{≤B}/√k < ∞ ⇒ noDivergentOrbit it is
circular. Known range: verified convergence of every z < 2^71 (cited, not rechecked here)
gives E_cyc(B, L) for all B < 2^71 and every L, so R_cyc(B_k) = 0 whenever B_k < 2^71
(for B_k = k^ξ: all k < 2^{71/ξ}); E_stay additionally needs the peaks of z ≤ B_k below
L_k, which holds on our windows from k = 21 (3X) and k = 16 (kX) at B = k³ and at every
k ≥ 12 for B ≤ k². A finite range gives nothing for the series.

**(H1) Hoped (supported by the per-component table).** If a nontrivial cycle or a divergent
orbit with least element m existed, its component would carry disagreement mass ≈ c/m
with c of order 1–20 at every large k, not o(k^{-1/2}). Then R is a dichotomy: exactly 0
for all large k when the open step holds (with the peak bound for stay), and of order
k^0 when it fails. There is no regime in which a k^{-δ} saving on the remaining part is
the natural statement: the cut at B has moved all of the "power saving" question into
the removed part and left the qualitative open step in the retained part.

## 3. Obstruction (paper + Computed)

Grammar excluded (paper): an upper bound on D^{≤B} = R(B) whose arithmetic inputs are
among
- I1 synchronized merger failure F_m(a) ≪ sqrt(log(2+|a|)/m) (parity words only);
- I2 trit resampling of (V_m, P_m) (removed in n-2fcc989424, listed for completeness);
- I3 the one-point positive integral comparison (cap-flux (2)–(3));
- I4 the small-atom bound π_v{a(y) > B} ≪ B^{-γ+ε} and the representative count;
- I5 elementary facts: binomial tails over complete periods, internal invariance,
  constancy of labels on components, the domination (★) of n-6c65f09323.
All five hold for the delayed comparisons in the planted-5 world (n-0003eeabed, last
paragraph, for I1–I4; I5 by construction), and there R_cyc(16) = 0.060..0.083 of XN on
every window with √k·R rising (Computed). Any bound from I1–I5 alone is therefore at
least the planted value at these k, and, if the planted mass stays of order one (Hoped;
it would follow from a positive-predecessor input for 1 and 5 as in n-890ae50f28 §4),
cannot tend to 0 at all. The same holds with 3x+5 and 3x−1 (genuine cycles) as controls
for the cycle bit. For the stay bit the planted-5 world with 5 live is not a control (its
stay labels equal those of 3x+1 cell by cell); the informative stay controls are
late.md's exit-at-5 (R(16) = 0.083) and 5x+1.

Not excluded: an input false in planted 5 that is weaker than E_cyc / E_stay. The one
candidate shape is a **thin exceptional basin** statement: "the component of a nontrivial
cycle or of a divergent orbit carries o(k^{-1/2}) of the delayed mass." It is not a
restatement (it allows exceptional orbits whose basins are thin), but every small
non-1 component we can see, in every world, carries ≈ c/m with c of order 10, so we
have no evidence for it (H1 says the opposite).

## 4. erichou's carry charge in the planted world (n-890ae50f28, Computed)

R(j, s) = Pr[f(y) = 0, f(3^s y − 1) = 1], f = reaches 1 before the plant 5, y uniform in
[2^j, 2^{j+1}) (exhaustive j ≤ 20, 20,000 seeded samples for 21 ≤ j ≤ 40; `ec.py`,
`data/ec_planted5.txt`):

| j | 8 | 12 | 16 | 20 | 24 | 28 | 32 | 36 | 40 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| R(j, 2) | .051 | .056 | .047 | .046 | .046 | .045 | .039 | .039 | .039 |
| R(j, 3) | .051 | .060 | .051 | .051 | .048 | .047 | .045 | .044 | .046 |
| Pr[f = 0] | .938 | .940 | .936 | .938 | .939 | .938 | .937 | .938 | .938 |

Q_K = √K/(sK) Σ_{j=K/2}^{K} R(j, s), s = ⌊K^{1/3}⌋: 0.053 (K = 8), 0.058 (16), 0.064 (24),
0.047 (28), 0.049 (32), 0.051 (36), 0.051 (40): flat, not summable on K = 4^i, as a
planted control should be. Two observations. (a) In the planted world f = 0 is the
majority (0.94: the plant sits on the main highway 10 → 5 → 8), and R ≈ 0.8 ×
Pr[f=0]Pr[f=1]. (b) **Proved (one line):** R(j, s) ≤ Pr_{y ∈ octave j}[f(y) = 0]. So in
3x+1 his sufficient condition holds as soon as the density of starts in octave j that do
not reach 1 is ≪ j^{-1/6}(log j)^{-1-ε} (then Q_{4^i} ≪ i^{-1-ε}). That is a density
statement: unlike E_cyc / E_stay it is not the open step in disguise; it is a rate in
"almost all integers reach 1", which is itself open (Tao 2019 gives logarithmic density
for almost bounded values, not reaching 1).

## 5. Files

- `rm.py` (numpy, the version run; imports `widths`, `count_below`, `WORLDS` from
  `../d168-label-disagreement/ld.py`): `uv run --with numpy python rm.py --kmin 12 --kmax 22
  --world 3x+1 > rm_3x+1.jsonl`. k = 22: 150–220 s per world, under 1.5 GB.
- `rm_ref.py` (stdlib reference, union-find): `python3 rm_ref.py 13 3x+1p5 3X`.
- `report.py`: `python3 report.py data/rm_*.jsonl.gz > tables.md`.
- `ec.py` (stdlib): `python3 ec.py > data/ec_planted5.txt` (about 3 minutes).
- `data/rm_<world>.jsonl.gz`: one row per (k, cap, bit) with the full (a, b) split at B = k³
  and the components of [1, L] with least member ≤ k³.
