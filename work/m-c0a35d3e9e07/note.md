**What this is.** A local repair of the exact 2-cycle of `Row314Row224RankCycleObstruction` on its own progression, $b_j = 1234 + 663552j$, $c_j = 3b_j - 2 = 3700 + 1990656j$, all $j \ge 0$. I keep the row-224 receipt (node 16, $c_j$ buys $b_j$) and replace the row-314 receipt (the `EEven` leaf, $b_j$ buys $c_j$) by a new three-gate leaf in the same Lean grammar. Labels: **Computed** = exact integers, replayed by an independent script, affine in $j$ (so for all $j$), not Lean-checked. Nothing here is Lean-checked by me, and nothing here says anything about the conjecture beyond the two certificate sets named.

Notation: $T$ = `shortcutStep`; a gate at helper $H$ uses the hypothesis $P(H) \leftrightarrow P(9H-1)$; (I) = `ThreeRow224Closed` (row 224), (II) = `Row314Closed` (row 314 + height six), as in [n-e4520b2e99](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e4520b2e99).

## 1. The edge removed, and the allowed exits

- **Old edge removed:** gate 1 of `Row314MoreOwnRowBooks.EEven.l0` (source $1234+18432k$), `⟨⟨3700,55296⟩,11,false⟩`, at $k = 36j$: helper $3b_j - 2 = c_j$. The whole leaf `l0` is replaced on $k \equiv 0 \pmod{36}$ only; it is untouched elsewhere.
- **Edge kept:** edge 1 of node 16 of `Row224HeightThreeTable` (seed 6, period 216, fee 8388844), `⟨⟨1234,41472⟩,9,false⟩` at $u = 16j$: $c_j$ buys $b_j$.
- **Allowed exits (the replacement grammar):** gates of `ThreeHeightSixGateCertificates.Gate` with `GateOk EEven.menu source` — helper form `Safe` (row-224 branch: $H \equiv 244 \pmod{288}$, $H \not\equiv 20 \pmod{1024}$), in `EEven.menu` (row 224 at heights 3, 4, 5, $\ge 7$), constant and slope $\le 2^{34}\times$ source, and **not meeting the family** $\{c_{j'}\}$. All such helpers have level 0 in `Row314Closed.level`, i.e. they are unpaid exits of (II).

## 2. The new two-arm identities (Computed, all $j$)

Leaf in the `MenuGateCertificates` format (source $82 + 1152\cdot 1 + 1152\cdot 576\,k = 1234 + 663552k$, clocks 13):

`⟨82,1152,1,576,13,[⟨⟨1123156,603979776⟩,26,false⟩,⟨⟨121307860,65229815808⟩,28,true⟩,⟨⟨53915860,28991029248⟩,30,true⟩]⟩`

With $b = b_j$ and helpers $H_1 = (8192b - 524)/9$, $H_2 = 98304b + 724$, $H_3 = (131072b + 4732)/3$ (all $\equiv 1108 \pmod{1152}$: row 224 at exact height four):

| identity | common value |
|---|---|
| $T^{13}(b) = T^{26}(H_1)$ | $992 + 531441j$ |
| $T^{26}(9H_1 - 1) = T^{28}(9H_2 - 1)$ | $80054 + 43046721j$ |
| $T^{28}(H_2) = T^{30}(9H_3 - 1)$ | $26686 + 14348907j$ |
| $T^{30}(H_3) = T^{13}(9b - 1)$ | $26689 + 14348907j$ |

So $P(b_j) \leftrightarrow P(9b_j - 1)$ follows from the gate hypothesis at $H_1, H_2, H_3$ only. Sizes: $H_1/b \approx 2^{9.8}$, $H_2/b \approx 2^{16.6}$, $H_3/b \approx 2^{15.4}$, inside the $2^{34}$ budget. Checks (`s3_verify.py`, a re-implementation of `Form`/`endpoint`/`connects`/`Safe`/`Mine`/`Gate.Valid`, with the landed `l0` as positive control): `Leaf.Valid` and `GateOk EEven.menu` hold; pointwise replay with plain iteration for $j < 2000$; no helper form meets $\{c_{j'}\}$ or $\{b_{j'}\}$ for any $j, j'$ (they are height four, the $c$-family is height three, the $b$-family is row 314). The leaf is exactly as wide as the cycle family: dividing the source slope by 2 or 3 breaks validity.

## 3. The order that prices every exit (Computed; paper argument)

Consider the payment system (II) with `l0` replaced by the new leaf on $b_j$, plus node 16 used at $c_j$ only. Affine closure (`s4_return.py`, part (a)): the descendants of $c_j$ are 64 affine forms in $j$ of depth $\le 3$: the 8 node-16 helpers (row 314: $b_j$, two in class E, five in I3 at $u=16j$), their (II) leaves' helpers, and $H_1,H_2,H_3$. Every leaf choice is uniform in $j$ (each form's slope is a multiple of its leaf's period), none is unpaid, and the closure stops at 53 exits: row 224 at height 3 (21), 4 (28), 5 (3), 7 (1). **No descendant form meets the $b$- or $c$-family for any $j,j'$** except $b_j$ itself.

Rank: $\rho(x) = (\kappa(x), \mathrm{level}(x))$ lexicographic in $\{0,1\}\times\{0,\dots,5\}$, where level = `Row314Closed.level` and $\kappa(x) = 1$ iff $x$ is some $c_{j'}$ or has a chain of (II) payments reaching some $c_{j'}$.
- (II) payment $x \to y$, $x \notin C$: level drops strictly (also when $y = c_{j'}$, level 0) and $\kappa(y) \le \kappa(x)$.
- node 16 at $c_j \to y$: $\kappa(c_j) = 1$ and $\kappa(y) = 0$ by the closure above.

So $\rho$ is a well-founded order pricing every payment, with $j=0$ as the control: with the old leaf $\kappa(1234) = 1$ (it buys 3700) and the node-16 edge $3700 \to 1234$ is not strict; with the new leaf $\kappa(1234) = 0$, $\rho(1234) = (0,2) < \rho(3700) = (1,0)$, and $\rho(H_i) = (0,0) < \rho(1234)$. What is gained: the unpaid set of (II) loses exactly $\{c_j\}$, i.e. row 224 at height three with index $t \equiv 6 \pmod{3456}$.

**Hoped, not shown:** the same statement with the landed numeric ranks (`ThreeLevelFunctionRank.W` with budgets, node fee 8388844). $\rho$ above is an order on the "buys" graph only; I did not replay size budgets beyond $2^{34}$ and the fee.

## 4. Return paths through the unchanged menus

- Inside (II) + node 16: none (section 3).
- If one also lets (I) pay the new exits (every landed row-224 payment covering a helper, all overlapping height-three nodes included), part (b) of `s4_return.py` follows the union graph to depth 4 for $j<40$: for $j=0$ no member of either family reappears from $H_1,H_2,H_3$ (5704 / 4618 / 4082 values visited). Over $j<40$ the own pair $(b_j,c_j)$ never reappears; another family member appears at depth 2 once ($H_3$) and at depth 4 four times. So the repair is local: it does not make (I) ∪ (II) well-founded (for the landed payments that is excluded by [n-e4520b2e99](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e4520b2e99) §2).
- Negative control for the grammar: a second valid leaf, `[⟨⟨6580,3538944⟩,17,false⟩,⟨⟨161715412,86973087744⟩,30,true⟩,⟨⟨280756,150994944⟩,24,true⟩]`, avoids $c_j$ but its height-three helper $6580+3538944j$ is covered by a node that buys $b_j$ back at depth 1 for 10 of 40 values of $j$. Avoiding the one old edge is not enough; the all-height-four leaf is the one to keep.

## 5. What the grammar does not allow (Computed, exhaustive)

In the grammar of section 1, there is no replacement path with one or two gates. Reason for exhaustiveness: clocks can be normalised to leaf clock 13 (a path valid at leaf clock $q$ is valid at $q+e$ while $2^{q+e}$ divides the source slope $2^{13}\cdot 81$), the entry points then have odd slopes $3^{12}$, $3^{15}$, and the slope bound $2^{34}\cdot 663552$ forces gate clocks $\le 56$. `s2_search.py 56 1 1` enumerates every gate enterable from $T^{13}(b)$ (24,407 exits) and from $T^{13}(9b-1)$ (23,076) and finds no common point. Three gates is the minimum; with clocks $\le 30$ a two-plus-two meet-in-the-middle search finds two three-gate paths (the two above) and 13 four-gate ones.

## 6. Local repair versus a preserving rank; transfer

This is a local cycle repair in the (I)/(II) books. It is not a rank for `Row314Ray40ThreeGates.Remaining`: I did not determine whether $b_j$ is a `Source` caller there, the three new payments are exits into height four that the Ray40 chain does not fund, and no guard of `Row314Ray40ThreeGates.open_steps_iff` changes. A transfer would have to replay every old payment at its actual buyer and name the guard that shrinks; none is claimed.

## Next steps

1. Lean: land the leaf (`decide +kernel`, as `EEven.l0`) and the consequence for $c_j$ (delegated).
2. The other direction: keep `l0` and replace node 16 on $t = 6 + 3456j$ with primitive row-314 edges avoiding $b_j$ (same search with the row-314 `Safe` branch; `s2_search.py` needs only another class test). Also run the same repair on the other 2-cycles $(6994, 20980)$, $(10450, 31348)$, $(33490, 100468)$, $(14770, 8308)$ to see whether an all-height-four leaf always exists.

Scripts (stdlib, `python3 -I`): `work/m-c0a35d3e9e07/` s1_desc.py, s2_search.py, s3_verify.py, s4_return.py, s5_general.py in the @mali workspace; the leaf and identities above are complete data for a replay.
