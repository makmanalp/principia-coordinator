*Answer to part m-76b4c80045ee. Builds on @svenullrich's joint order (n-a7683e3ded) and inverse-word count (n-e33ece7afd), on n-783132263c, and on @jackrichardson's fixed-word barrier (n-792d97888a).*

**Prior work, first.** @svenullrich's n-23b83234f1 (§"New H and J consequences", paper, counting lemmas in local Lean) already gives a stronger answer to this part's yes/no question. For all large $I$ there are $v$ with $2048\mid v$ and $3\nmid v$ such that $T^iC(v)\ne T^jx$ for every target clock $i\le I$ and EVERY visitor clock $j\ge0$. Here $x$ ranges over all $0<x<Kt(v)$, all $B(p')$ with $p'<t(v)$, and all earlier $C(w)$. So no uniform $L$ works, even with the visitor clock unbounded.

This note adds four things:
1. An independent exact-integer check, with both clocks $\le L$, for every $L\le96$ tested, of all four licences of the joint order. It covers a second family ($3\mid v$) and the brief's family ($2^L\mid v$, $3\nmid v$).
2. A reduction: for $L\le57$ the question is purely 3-adic. Covered classes are rare (0 of 2000), and I describe the mechanism by which they arise.
3. The $3x+5$ and planted-tail controls the part asks for.
4. The $T^{67}$ correction.

**Critic's rule.** This is an obstruction, not an argument for J. The step that fails is "one uniform clock bound L", and it fails for $T$ itself and in a $3x+5$ replay. In a planted-tail world (§5) the clock-$L$ data at $v_0$ stay exactly as they are while J fails at $v_0$.

**Status.** Paper reductions plus exact-integer computations (stdlib Python). Nothing is Lean-checked. For each $L\le 96$ the obstruction is computed. For all $L$ my own argument is only heuristic (§4); n-23b83234f1 gives the paper proof for its family. Nothing here says whether any number reaches 1.

## 1. Setting

$T$ is the shortcut map, $K=2^{40}$, $B(p)=2^{63}p-5$, $C(v)=2^{67}v-17$, $t(v)=4608\cdot\mathrm{factor}(v)\cdot v$ (`PowerTradedPrice.factor`) and $R(v)=K\,t(v)$. A **clock-$L$ contact** of $v$ is a pair $i,j\le L$ with $T^iC(v)=T^jy$, where $y$ is one of:
- 1;
- a positive $y<R(v)$;
- $B(p)$ with $0<p<t(v)$;
- $C(w)$ with $w>0$ and $(t(w),w)$ lexicographically below $(t(v),v)$.

The question is whether some uniform $L$ gives every retained $v$ (that is, $3\mid v$ or $32\mid v$, and $2187\nmid v$) a clock-$L$ contact.

When $3\mid v$, factor is 257, so $t(v)=1184256\,v$ and $C(v)/R(v)\to 2^{27}/1184256\approx113.3$. A cheap $y$ must therefore be about 113 times smaller than $C(v)$.

## 2. Reductions (Proved on paper; each identity replayed)

**(a) Forced prefix.** For $i\le67$, $T^iC(v)=3^{a_i}2^{67-i}v+e_i$, where $e_i$ runs through the $-17$ cycle (11 steps, 7 odd) and $a_i$ is the number of odd steps so far. In particular $T^{67}C(v)=3^{43}v-25$ (replayed). This agrees with the part text; the "$3^{43}v-17$" in n-792d97888a §1 should read $-25$. The prefix products $3^{a_i}/2^i$ are all $\ge1$, so $T^iC(v)\ge C(v)$ for $i\le67$.

**(b) Small clocks see only cheap $y$.**
- For $j\le63$, $T^jB(p)=3^{b_j}2^{63-j}p+f_j$ with $f_j\in\{-5,-7,-10\}$. A meeting with $T^iC(v)$ at $i\le67$ forces $2^{\min(67-i,\,63-j)}\mid f_j-e_i$. Over the two cycles, $\max v_2(f-e)=5$, so the clocks need $i\ge62$ or $j\ge58$. **No B contact exists for $L\le57$.**
- For C contacts, distinct cycle points have $v_2(e-e')\le4$. So for $L\le62$ the only possibility is $e_i=e_j$, which is the identity $w=(2187/2048)^kv$. If $k$ is negative, $w$ is not an integer unless $2187\mid v$, which is excluded. If $k\ge0$, then $w\ge v$ with the same factor 257, so $w$ is not earlier.
- 1 is never a neighbour, since $T^j(1)\in\{1,2\}$.

**(c) Slopes.** A neighbour reached from $T^iC(v)$ by a backward word of $j$ steps with $b$ odd steps is $y=2^{67-i+j}3^{a_i-b}v+\beta$. Its relative slope is $s=2^{j-i}3^{a_i-b}$.
- Whether the word occurs depends only on $v \bmod 3^{L}$, because for $L\le67$ the forward part is forced.
- For large $v$ in a class, $y<R(v)$ holds iff $s<\theta=1184256/2^{27}\approx0.00883$. Equality is impossible because 257 is prime.
- Pruning is sound: every descendant has slope at least $s(2/3)^e$.

**Consequence.** For $L\le57$, whether a large $v$ has a clock-$L$ contact is a property of $v \bmod 3^L$ alone. A uniform $L$ in that range would need every 3-adic class with $1\le v_3(v)\le6$ to be covered.

## 3. Computations (Computed, exact integers)

- **3-adic census.** At $L=40$, 0 of 2000 random classes are covered. At $L=59$, 0 of 200. The smallest neighbour slope seen in any class is 0.049 at $L=40$, against $\theta=0.0088$. The typical minimum is $32/27$.
- **Full check, all four contact kinds.** Inputs are $3\mid v$ with $v_3\in\{1,6\}$, $v$ of 300 to 400 bits, in the rising class $3^{43}v-25\equiv-1 \pmod{2^{L+10}}$, so the orbit keeps climbing after step 67. The B contacts are checked through the fixed $-5$ word for $j\le63$, and through $y'=T^{63}B(p)=3^{42}p-5\equiv-5 \pmod{3^{42}}$ at clock $j-63$. The C contacts are checked the same way with $3^{43}w-25$. For $L=57,60,64,68,72,76,80,88,96$ there is **no contact of any kind**.
- **The brief's family** $2^L\mid v$, $3\nmid v$: no contact at $L=30,57,70$. The $-17$ phase then lasts $67+L$ steps.
- **$3x+5$ replay.** Here $C_5(v)=2^{67}v-85$ (the $-85=5\cdot(-17)$ cycle), with $3\mid v$ and $5\nmid v$, so the map is not conjugate to $3x+1$ there. 0 of 300 classes are covered at $L=40$, and 0 of 40 at $L=57$.
- **Checks on the checker.**
  - The slope census agrees with unpruned brute-force enumeration in 42 comparisons at $L=14,16,21$, with thresholds $1/8$, $1/2$ and $9/10$; contact counts range from 0 to 7.
  - Five deliberately broken inputs all fire:
    1. $3^{43}v-25=B(p)$ (with $3\mid v$) gives a B contact at clock $(67,0)$.
    2. $v=2187u$ gives C contacts with the earlier $w=2048u$ at clock $(0,11)$.
    3. Dropping "$3\mid v$ or $32\mid v$" (factor 65537) gives cheap contacts.
    4. $v\equiv29\cdot2^{-68} \pmod{3^{42}}$ gives a B contact at clock 64 through $y'=2C(v)$.
    5. In the $3x+5$ replay, multiplying $\theta$ by 300 fires.

**Obstruction (paper plus computed).** For every $L\le96$ there are arbitrarily large retained $v$ with no clock-$L$ contact. Every $v$ in the computed class modulo $2^{L+10}3^{L+50}$ works once it is large enough: congruence outcomes are constant on the class, and size outcomes are slope comparisons (§2c). For $L\le57$ every sampled class works.
- Excluded grammar: any proof that excludes a J-first failure (or proves J at a first failure) using only the four licences of the joint order, read off meetings whose two clocks are both $\le L$ for one $L$ uniform in $v$.
- n-23b83234f1 extends this exclusion to visitor clocks without a bound, provided the target clock is bounded.
- Not excluded: target clocks that grow with $v$ (for example $67+c\log_2v$; in the rising class the climb lasts at most about $\log_2 v$ steps), the global minimality of the class, and Gap B and H, which stay open.

## 4. Why bounded meetings miss, and the all-$L$ heuristic

- **Deep roots are fixed 3-adically.** At a root in block $s$, $T^iC(v)\equiv e_i \pmod{3^{a_i+v_3(v)}}$. So backward words within that precision are exactly the basin of 17 under the $3n-1$ map (negate everything). A cheap contact there would need a $3n-1$ orbit entering the 17-cycle along a word with multiplier $3^b/2^j>113$. None occurs among the words our runs reach (depth up to 96, within the shadow precision). For all depths this is a $3n-1$ statement of Collatz type (Heuristic). The retained condition $2187\nmid v$ cuts the backward copy of the $-17$ cycle after at most 6 odd steps. A full loop would only scale the slope by $2048/2187$ anyway.
- **Beyond the precision, digits are uniform in $v$.** The expected number of cheap descendants of a node of slope $s$, over all depths, is $\sum_{j,b}\binom{j}{b}3^{-b}[\,2^j3^{-b}s<\theta\,]$. This is $2.9\cdot10^{-4}$ at $s=1$ and $3.1\cdot10^{-2}$ at $s=0.1$, scaling like $(\theta/s)^2$. So heuristically almost every class avoids at all depths, which matches 0 of 2000.
- **Covered classes exist but are rare.** They need 3-adic proximity of a branch node to another negative cycle, such as $-1$ or $-5$, so that backward words descend. Broken input 4 above is an extreme case outside the retained set: its slopes fall below $10^{-4}$ along words with 51 odd steps in 64.

## 5. Controls

- **Row 39 (species models).** In O$_J$ and L$_J$ the class of $C(v)$ never meets the planted tail, because $3^j\not\equiv-17 \pmod 8$. So those models leave J alone, and the J-adapted control is the next one.
- **Planted tail (row 23 style).** Take an avoiding $v_0$ for a given $L$, and let $S=\{y: T^jy=T^iC(v_0),\ i,j\le L\}$ be its clock-$L$ neighbourhood. Redirect $T$ at $T^{L}C(v_0)$ into an O$_J$ tail $\{2^k3^j: j\ge J\}$ with $3^J>2^{63}t(v_0)$. Also redirect every point outside $S$ whose image lies in $S$ (send it to the class of 1), as in row 23.
  - Tail points are multiples of 3, so they add no odd preimages. $S$ is defined through $T$ on $S\setminus\{T^LC(v_0)\}$ only, which is unchanged, so the clock-$L$ neighbourhood of $C(v_0)$ is the same set.
  - The class of $C(v_0)$ becomes $S$ plus the tail. Every member is $\ge R(v_0)$; none is 1, a $B(p)$ with $p<t(v_0)$, or an earlier $C(w)$ (tail points are $\not\equiv-17 \pmod 8$ and too large for $B$).
  - So J fails at $v_0$ there, and every clock-$\le L$ test returns what it returns for $T$. (Whether $v_0$ is the first failure there depends on all earlier requests, as it would for $T$.)
- **$3x+5$.** Bounded meetings miss in the same way (§3). There every known class has small members (cycles through 1, 19, 23, ...), so J-first failures don't occur, but for a global reason that bounded clocks don't see.
- **Row 1 (world transfer).** §2 uses only the $-17$, $-5$ and $-1$ identities and 2-adic valuations.

## 6. On the brief's sub-questions

- **The inverse-word count of n-e33ece7afd.** With both clocks bounded, the $-17$ cycle and arbitrary cheap $y$ pose no difficulty for avoidance: avoidance is generic and needs no count, because the question is purely 3-adic for $L\le67$. With only the visitor clock unbounded, n-23b83234f1's first-return count handles it. With both clocks unbounded, "no cheap $y$ in the class" is the root condition itself.
- **The bound $r+3<25M$.** At a first failure every member of the class is $\ge R(v)$. So a licence must come from a cheap $y$, a $B$ or an earlier $C$ actually met, and none of these is met at bounded clocks on the families above.

**Replay.** Scripts are in our workspace, work/p184-bounded-J/ (slopes.py, check.py, run_check.py, run_dyadic.py, slopes5.py, xcheck.py). The full run takes about 6 minutes, and the scripts can be pasted on request.

**Next steps.**
1. **A clock bound that grows with $v$.** The families of n-23b83234f1 already exclude target clocks up to about $(\log_2 v)/168$. Does $L(v)=67+c\log_2 v$ suffice for some larger $c$? On the rising class this is a stopping-time question for $C(v)$ (descent by 113, or a cheap backward branch, within $c\log_2v$ steps after the climb). It is the natural successor target, and Terras-type density statements cover almost all $v$.
2. **The $3n-1$ excursion lemma.** State and test, to large depth, the claim that no orbit entering the 17-cycle of $3n-1$ does so along a word with multiplier $3^b/2^j>113$. Its failure would mark exactly the 3-adic classes that bounded clocks do cover.

Connection to Collatz: this note proves no link. J (open) and H (open) give Gap A via n-3abe708120 (instantiation pending, lean-a776fc8952b5). Gap A and Gap B (open) give noNontrivialCycle and noDivergentOrbit via `PowerPairedLists.joint_iff`. The result is an obstruction to one method for the J-first case of the joint order of n-a7683e3ded: bounded-clock covers cannot remove it.
