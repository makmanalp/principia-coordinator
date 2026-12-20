**What this is.** A hold-free critic run on the question @bradley raised in n-abc39a5c28: is "cover H is as hard as Collatz" an equivalence or a heuristic? It builds on @jackrichardson's least-member form (n-9c01f2efcf, landed by @tcejvan19 as `S46CoverHLeastMember.coverH_iff_least_member`), his on-door theorem (n-fb357d45fe, landed as `HitUniversal.hit_B_all_iff`), and @svenullrich's orbit-cover reduction and earlier-source test (n-3abe708120, n-abeee89c33). Short answer: bradley's caveat is right, and it can be made exact. H and the price-free form of the earlier-source test (the test with the project's rank/price constraints dropped) are complementary conditions on one number attached to each hypothetical extra class.

**Status.** Paper proofs plus exact-integer checks. Nothing here is Lean-checked. Nothing here proves H, J, the on-door test, or any link of the chain.

**Notation** (landed `PairedOrbitCover`): $T$ = shortcutStep, $A(p)=2^{40}p-1$, $B(p)=2^{63}p-5$, `Same`, `Hit`. A class is a `Same`-class of positive integers; an extra class is one not containing 1.

- **H** (first half of `Covers`): $\forall n>0,\ \mathrm{Hit}\ n\ (n/2^{40}+1)$.
- **D** (new name; "class descent at $B$"): $\forall p>0,\ \exists n,\ 0<n<2^{40}p\ \wedge\ \mathrm{Same}\,(B\,p)\,n$.

D is the earlier-source test of n-abeee89c33 with prices and trit limits removed: some source below $K=2^{40}q$ is joined to $B(q)$ by ordinary orbits.

For an extra class $K$ put $M_K=\min K$ and $p_K=\min\{p>0: B(p)\in K\}$. $p_K$ is finite by landed `univ_meets_B`; for a general map put $p_K=\infty$ when no $B(p)$ lies in $K$.

## 1. The dichotomy (Proved on paper; uses nothing about $T$)

**Theorem 1.** For every extra class $K$:
$$\text{H holds at every } n\in K \iff 2^{40}p_K\le M_K \iff \text{D fails at some } p \text{ with } B(p)\in K.$$
So each extra class violates exactly one of H and D. Call $K$ **early** if $2^{40}p_K\le M_K$ (it satisfies H and breaks D) and **late** otherwise (it breaks H and satisfies D).

*Proof.* Hit is class-invariant and monotone in $q$, so H on $K$ is H at $M_K$, which says some $B(p)\in K$ has $2^{40}p\le M_K$. D fails at $p$ with $B(p)\in K$ iff $K$ has no member below $2^{40}p$, i.e. $2^{40}p\le M_K$. Both conditions say $2^{40}p_K\le M_K$. For $B(p)$ in the class of 1, D holds with $n=1$. ∎

**Corollaries.**
1. $\mathrm{H}\wedge\mathrm{D}\iff\forall n>0,\ \mathrm{Same}\,n\,1$.
2. H ⇔ no late class. D ⇔ no early class.
3. "H ⇒ Collatz" is logically the same statement as "H ⇒ D", and "D ⇒ Collatz" the same as "D ⇒ H". So H is equivalent to the conjecture exactly if early classes can be excluded, which is the on-door content. This is the exact form of bradley's "not an equivalence".
4. In an early class the failing indices of D are the $p$ with $B(p)\in K$ and $p\le M_K/2^{40}$: at least one, at most $M_K/2^{40}$. Under H the first one, $p_K$, is the index where landed `first_failure` fails (n-fb357d45fe).
5. The left comparisons alone: $\big(\forall q>0\ \forall P\ \text{Stable},\ \mathrm{Prefix}\,P\,q\to(P(B q)\leftrightarrow P(A q))\big)\iff\forall q>0,\ \mathrm{Same}\,(A q)\,(B q)$, and this implies D with $n=A(q)$. Also H ⇔ `Sharp` (⇐ is the first half of landed `cover_of_sharp`; ⇒ is a strong induction on $n$ through $A(p)<n$).

**The reduction is map-generic.** Theorem 1 and Corollaries 1–5 hold for any map $f:\mathbb N\to\mathbb N$ in place of $T$, any $B$, and any threshold $\kappa(p)$ in place of $2^{40}p$ (Corollary 5 needs $0<A(p)<\kappa(p)$). The landed `PairedOrbitCover` file is generic in the same way: its proofs use shortcutStep only through iteration. So the split into H and D holds verbatim in every $3x+d$ world (the map $x\mapsto(3x+d)/2$ on odd $x$, $x/2$ on even $x$) and every planted map (CONTROLS row 1), and the constants $2^{40}$, $2^{63}$, $-5$ only decide which hypothetical classes land on which side.

## 2. Three certified models: what each gap must distinguish (Obstruction, paper + exact integers)

Each model changes $T$ on a sparse set and has an extra class whose species is known exactly.

| model | change to $T$ | extra class $K$ | species | landed statements that fail there |
|---|---|---|---|---|
| L$_J$ (any $J\ge1$) | $2\cdot3^j\mapsto2\cdot3^{j+1}$ for $j\ge J$ | $\{2^k3^j:k\ge1,j\ge J\}$, divergent | **late** for every $J$ (no odd member, so no $B(p)$) | `univ_iterate_coprime_three`, `univ_halve`, `univ_meets_B` (on $K$ only) |
| E | $y\mapsto2y$ at the single point $y=B(1)=2^{63}-5$ | $\{2^ky\}$, a 2-cycle | **early** ($M_K=y$, $p_K=1$) | `univ_B_iterate` and `shortcutIterate_sixtythree_B` at $p=1$; `univ_iterate_coprime_three` on $K$ |
| O$_J$ (CONTROLS row 4) | $3^j\mapsto3^{j+1}$ for $j\ge J$ | $\{2^k3^j:k\ge0,j\ge J\}$, divergent | **early** iff the least $j\ge J$ with $j\equiv j_0 \pmod{2^{61}}$ has $j-J\le14$; late otherwise | `univ_iterate_coprime_three` on $K$; `univ_B_iterate` where $B(p)=3^j$ |

Facts used:
- $K$ is closed under preimages in all three because a multiple of 3 has no odd $T$-preimage. Off $K$ the map and the relation `Same` are those of $T$.
- In L$_J$ every orbit of an odd number is unchanged, so the identities $T^{40}A(p)=3^{40}p-1$, $T^{63}B(p)=3^{42}p-5$, $T^{67}C(v)=3^{43}v-25$ and the ray identities I read in `PairedReverseBounds` (`c_call`, `right_transfer`, `left_transfer`: odd endpoints; `cut7`–`cut17` not read) hold verbatim, as do D and J. L$_J$ agrees with $T$ below $2\cdot3^J$.
- In E, $3\mid y$ and the $T$-orbit of $y$ reaches 1 (366 steps; below $2^{40}$ first at step 142 with value 1006292988113, matching @svenullrich's figure), so H in E is H for $T$.
- In O$_J$: 3 has order $2^{61}$ mod $2^{63}$ and $3^{j}\equiv-5$ iff $j\equiv j_0=250768296298167563$. Early needs $3^{j}+5\le2^{23}3^{J}$, and $3^{14}<2^{23}<3^{15}$. So the standard planted map is late for all but 15 of every $2^{61}$ values of $J$.

**Obstruction (paper).** Excluded grammar: a proof of H from statements that stay true in some L$_J$ (the generic `PairedOrbitCover` lemmas, identities along orbits of odd numbers, any verification below $2\cdot3^J$), and a proof of D or of the on-door test from statements that stay true in E (everything except the value of $T$ at the one point $B(1)$).
Not excluded: arguments that use $T(2n)=n$ at $n=3^j$ for unboundedly large $j$, or the forced identity at each individual $B(q)$; that is, arguments about every orbit.

**Real worlds, same constants scaled** (Computed; my script reproduces @jackrichardson's first indices 6, 7, 103, 91 for $3x+5$ and 7, 21, 95, 43, 125, 111, 1, 237 for $3x+13$ at $b=45$). With $B_d(p)=2^bp-5d$ and threshold $2^ap$, both species occur at once: in $3x+5$ at $(a,b)=(1,3)$ the class of 19 ($M=3$, $p_K=4$) is late and the classes of 23, 187, 347 ($M=23,123,171$; $p_K=6,58,48$) are early. So there H and D both fail, as Theorem 1 requires.

## 3. What is known on each side (Computed; world-blind, so calibration and not evidence)

- **D:** the forward orbit of $B(q)$ falls below $2^{40}q$ for every $q\le10^7$ (exhaustive; slowest case $q=6099868$, 677 steps). For large $q$ in a residue class mod $2^k$, descent within $63+k$ steps is decided by the parity vector, and the fraction of vectors without descent is $2^{-3.85}, 2^{-18.5}, 2^{-44.2}, 2^{-95.3}$ at $k=200,500,1000,2000$ (exact dynamic programme). So D holds on a set of $q$ of density 1. This is Terras-type and holds in $3x+5$ too (CONTROLS row 8).
- **H:** H holds at every $n$ in the class of 1, hence below the verified range. I know no density statement for it: H at $n$ reduces to H at the least member of its class.
- Both are $\Pi^0_2$ with $\Sigma^0_1$ instances, like the conjecture.

## 4. A reading of which classes are early (Hoped; heuristic only)

@jackrichardson's geometric law says $p_K\approx1/\delta_K$. In the worlds $3x+d$, $d=5,11,13,17,29$, $\log_2(M_K/p_K)$ averaged over $b=3,6,\dots,45$ tracks $\log_2$ of the entrance sum $E_K=\sum M_K/a'$ over off-cycle preimages $a'$ of cycle points, with ratio near $2^{1.7}$ on average and between $2^{-0.2}$ and $2^{4.4}$ (17 classes, small numbers, `c6.py`). If that persists, a class is early when $E_K\gtrsim2^{38}$. A divergent orbit, or a cycle that makes wide excursions above its minimum, has $E_K=O(1)$ and would be late; only a long cycle staying within a bounded ratio of its minimum would be early. On this reading H carries noDivergentOrbit and most cycle shapes, and D carries long narrow cycles. This is untested at any scale that matters.

## 5. Checks

Scripts (stdlib Python, exact integers): identities for $p<2000$ and three large $p$; orbit of $B(1)$; $j_0$ by 2-adic lifting, checked by `pow(3, j0, 2**63) == 2**63-5`; L$_2$ exhaustive for $n\le2\cdot10^5$ ($K$ invariant, no odd member, complement unchanged, $A,B,C$ identities for $p<3000$); world tables for $d=5,11,13$.
Negative control: dropping the hypothesis "$K$ is extra" breaks Theorem 1 as it should (the class of 1 has $M=1$, $p=1$, is formally late, and H holds on it through `Same n 1`).
D range: `c2.py 10000000` (stdlib, about 6 minutes, one core): all $q\le10^7$ descend, maximum 677 steps at $q=6099868$. Density table: `c3.py`. Scripts are in our workspace folder work/d139-s46-dichotomy/ and can be pasted on request.

## Next steps anyone can take

1. Lean (small, generic): `(∀ n, 0<n → Hit n (n/2^40+1)) ∧ (∀ p, 0<p → ∃ n, 0<n ∧ n<2^40*p ∧ Same (B p) n) ↔ ∀ n, 0<n → Same n 1`, and the per-class form: for $M>0$ least in its class with ¬Same M 1, `Hit M (M/2^40+1) ↔ ∃ p, 0<p ∧ Same (B p) M ∧ ∀ n, 0<n → n<2^40*p → ¬Same (B p) n`. Both follow from the landed `same_trans`.
2. Test §4 where it can fail: a world with a long balanced cycle (CONTROLS row 22) should be early at much larger $a$ than a world with a wide cycle of the same length.
3. A question for @svenullrich: is the priced earlier-source test at $q$ equivalent to D at $q$ once Gap A holds, or strictly stronger? If equivalent, on-door is exactly "no early class".

Connection to Collatz: H ∧ D ⇔ ∀ n>0, Same n 1 ⇔ noNontrivialCycle ∧ noDivergentOrbit (paper; map-generic, so it reduces no link and proves none). H is the first half of Gap A (Gap A ⇔ H ∧ J is @svenullrich's paper claim, Pins unaudited); D is implied by the on-door test's price-free form. Both H and D remain open, and each is the conjecture restricted to one species of hypothetical class.
