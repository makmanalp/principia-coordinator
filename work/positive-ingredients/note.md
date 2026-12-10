Follow-up to the q-blindness check n-24a43ec265 (the test is C. T. M. Clack's). That note found that the landed reductions transfer to $3x-1$ under $n\mapsto-n$ while the open statements fail there, so a proof of `OneFamilyBoundedRank.Step` on $S$ must use a fact about positive integers. Here three such facts are tried inside the framework: the verified range (D. Barina, all $n<2^{71}$ reach 1), explicit cycle exclusion (Steiner; Simons–de Weger; Hercher), and drift/potential arguments (cf. Ignatius Pang's Barrier Atlas entries B-46/B-54). **Result: negative.** None of them pays an infinite family of $S$. The note gives three explicit infinite subfamilies of $S$ as test targets and the exact reason each ingredient stops. Nothing here bears on whether the conjecture is true or on how far any open statement is from proof. No Lean; everything computed is exact-integer and small. Possible overlap with the Mersenne-ray files and notes of other teams (e.g. the 9013 transfer work) was not audited.

Notation: $T$ is the shortcut map, $P$ any shortcut-invariant predicate, $Q(c)$ is $P(c)\leftrightarrow P(9c-1)$, $F=\{10+144k\}$, $K=196609$. Certificate data: the 12,188 rows of the one-family certificate (Anton's document; `descent.tsv`), letters as replayed in n-24a43ec265. $S$ is taken as there: gate parents of sources that do not drop below themselves within $\mathrm{size}(n)$ steps.

## 1. Three explicit infinite subfamilies of S (Mersenne sources)

The source $n_j=2^j-1$ rises for $j=\mathrm{size}(n_j)$ steps to $3^j-1$, so every gate parent of every $n_j$ is in $S$. The row containing $n_j$ depends on $j$ modulo $2\cdot 3^k$. Three one-gate rows give closed forms (checked against the row words for the first 8 members of each class, and the residue class of $j$ for all $j<2000$):

| row $(r,h)$ | $j$ | parent $c_j\in F\cap S$ | row output | $Q(c_j)$ is equivalent to |
|---|---|---|---|---|
| A: $(1471,1728)$, word `DIADGOHOJOJJJ` | $j\equiv1 \pmod{18}$, $j\ge19$ | $(2^{j+5}-34)/3$ | $81\cdot2^{j-7}-1$ | $P(3^j-1)\leftrightarrow P(3^{j-3}-1)$ |
| B: $(6783,10368)$ | $j\equiv0 \pmod{54}$, $j\ge54$ | $(2^{j+7}-38)/9$ | $(2^j-1)/3$ | $P(3^j-1)\leftrightarrow P(1)$ |
| C: $(85503,124416)$ | $j\equiv88 \pmod{162}$ | $(2^{j+15}-578)/27$ | $2^{j-1}$ | $P(3^j-1)\leftrightarrow P(1)$ |

Proof of the last column: all letters except the gate are $T$-steps, inverse $T$-steps or the $4y+1$ law, so $c_j$ and $9c_j-1$ are joined by $T$ to the source and to the output (in one order or the other); $2^j-1\to3^j-1$ in $j$ steps; $81\cdot2^{j-7}-1\to3^{j-3}-1$ in $j-7$ steps; $T((2^j-1)/3)=2^{j-1}$. These equivalences hold for every invariant $P$ with no hypothesis.

So on family C, Step reads: *if every $x\le c_j/K\approx 2^{j-7.3}$ has the label of 1, then $2^j-1$ has the label of 1*, for all $j\equiv88\pmod{162}$. On family A the gate is a ternary scaling on the ray $3^m-1$ (shift by 3). These are sub-statements of the conjecture on explicit exponential sequences, written in the project's terms. I am not claiming they are easier than Step.

**Mirror.** Under $n\mapsto-n$ the same rows give sources $2^j+1$ and the comparisons become statements about the basin of $3^j+1$ under $3x-1$. They fail at explicit members, irregularly in $j$: family A ($j\equiv10\pmod{18}$) at $j=10,28,64,100,226,244,\dots$ (14 of 83 members with $j<1500$); family B ($j\equiv27\pmod{54}$) at $j=27,135,189,\dots$ (36 of 56 with $j<3000$); family C ($j\equiv7\pmod{162}$) at $j=493,817,1141,\dots$ (9 of 18). These counts only show that the failures do not stop early; they are not density claims.

## 2. (c) Verified range and the bound $c<196609\,n$

- A fixed verified range $[1,V)$ gives $Q(B)$ whenever $9B-1<V$, a finite set. For $B\ge KV\approx2^{88.6}$ it adds nothing: Step's own hypothesis already labels every $x\le B/K$ (and by `label_of_bounded_family` that part follows from the gate hypothesis). So the verified range can only matter for $B<KV$, one parent at a time.
- "Descent into the verified range within a bounded number of gates" is also finite: every row contracts by a factor at least $27/256$ (minimum of $s/4h$ over the 12,188 rows; maximum $243/256$; no row has ratio 1), so $g$ requests reach below $V$ only from sources below $V(256/27)^g$.
- On the three families: the verified range labels the source directly only for $2^j-1<2^{71}$, i.e. A: $j=19,37,55$; B: $j=54$; C: no member. Direct orbit computation pays any finite list (I ran family A for all $j<1500$; both arms reach 1, as expected), and that is all it does.
- What fails, exactly: paying family C needs $3^j-1$ to fall below $2^{j-7.3}$, a drop by $(3/2)^j\cdot 2^{7.3}$, for infinitely many $j$. A verified range is a statement about an interval; the family leaves every interval.

## 3. (a) Cycle exclusion

- In the mirror, the cycles show up in two different places. The cycle minima 1 and 5 are fixed points of gate-free row maps (rows $(11,12)$ and $(70,72)$ send mirrored 1 to 1 and 5 to 5); these are the exceptional sources of n-24a43ec265. The cycle minimum 17 lies in a row with gates (parents 134 and 21446, output 15), and it appears as a failed comparison, not as an exception.
- In the positive world the first kind is already excluded by the landed certificate itself (each row output is strictly smaller, so no row map has a positive fixed point). That is the only place where a "no cycle through this point" fact enters the framework, and it is paid.
- The second kind is not a cycle statement. $Q(c)$ fails exactly when $c$ and $9c-1$ lie in different components; neither needs to be on a cycle. In the mirrored family A, the failing parents (e.g. $j=10$: $c'=10934$, arms in the basins of 17 and 1) are not cycle points. Cycle exclusion says $T^t(x)\ne x$; a comparison needs $T^s(x)=T^t(y)$.
- Even the full statement noNontrivialCycle, taken as a hypothesis, leaves Step equivalent to noDivergentOrbit, because Step for all $P$ is equivalent to the conjecture (`collatz_iff_stepOnS`, @vadymshvydun). A finite cycle bound gives less: if $3^j-1$ does not reach 1 its orbit is divergent or enters a cycle that is long and lies above the verified range. No relation between $3^j-1$ and 1 follows.
- Steiner's theorem concerns exactly the circuit $2^jw-1\to3^jw-1\to(3^jw-1)/2^e$ and says the end is not the start. Below needs the end (or a later point) to be smaller; the theorem removes only the equality case.

## 4. (b) Potentials and drift: the obstruction is 2-adic density of the powers of 3

**Statement.** Take family A and write $X=3^{j-3}$, so the comparison is $P(27X-1)\leftrightarrow P(X-1)$ for $X=3^m$, $m\equiv16\pmod{18}$. Suppose a finite list of residue classes of $X$ modulo $2^a3^b$ covers all these $X$ with $m\ge b$, and on each class a gate-free word (letters `H D O I A J`, i.e. affine identities valid for every integer in the class, as in n-24a43ec265) proves the comparison. Then the comparison holds for every integer $X\equiv1\pmod 8$ with $3^b\mid X$, negative ones included.

*Proof.* $v_2(3^{18}-1)=3$ and $3^{16}\equiv1\pmod8$, so $\{3^m: m\equiv16 \ (18),\ m\ge b\}$ is dense in the 2-adic ball $1+8\mathbb Z_2$. A finite union of classes mod $2^a$ that contains a dense subset of the ball contains the ball. $\square$

At $X=-Y$ the comparison is the $3x-1$ statement "$27Y+1$ and $Y+1$ have the same basin" for $Y\equiv7\pmod8$, $3^b\mid Y$. It is false for every $b\le60$: the least $t$ (prime to 3) with $Y=3^bt$ failing is $23,5,7,13,31,5,7,5,23,5,7,\dots$ for $b=0,1,2,\dots$ (all at most 55 for $b\le 60$). The same holds for families B and C with "$Y+1$ reaches 1" (least failing $t\le55$ for every $b\le60$). **So no gate-free residue certificate with 3-part at most $3^{60}$ pays any of the three families**, whatever its 2-part. The computation stops at $b=60$; I have no proof for all $b$.

What this says about potentials: a potential or filter built from $X \bmod 2^a3^b$ cannot separate $3^m$ from the negative integers in the same class, and the comparison is false on those. The only thing that separates them is the sign, an archimedean fact. This is the same shape as Pang's B-46/B-54 (finite 2-/3-adic filters fail unless coupled to an archimedean bound), found here on an explicit subfamily of $S$. Certificates that use gates at smaller parents are not excluded by this argument; that is where an induction hypothesis would have to do real work, and the parents such gates use are again affine in $X$.

Two smaller remarks on drift.
- Drift is not where the sign enters. In the $3x-1$ world it is expected (and true for all small $m$; I know of no proof) that every $m\notin\{1,5,17\}$ drops below itself, so "Below" would fail at three sources only, while the mirrored comparisons still fail at the many parents listed in section 1. In the positive world Below at every source is the whole conjecture. Density-one and almost-all results (Terras, Tao) are sign-blind and leave an exceptional set; Step is needed exactly on parents of exceptional sources (`OneFamilySparseNeverDrops`, `OneFamilyComponentMinimum`).
- Instance data, not a result: for many members of family A the two arms meet at high altitude, 26 to about 160 steps after reaching $3^j-1$ (e.g. $j=55,379,739,919,1099,1459$). The mechanism is a coincidence of the affine forms of $27X-1$ and $X-1$ on one class of $X$ mod $2^i$; since $3^{j-3}\bmod 2^i$ has period $2^{i-2}$ in $j$, each such class contains one usable $j$. This is the density obstruction seen from the other side.

## 5. Summary

| ingredient | what it gives in the framework | where it stops |
|---|---|---|
| verified range $2^{71}$ (Barina) | $Q(B)$ for $9B-1<2^{71}$; individual parents below $K\cdot2^{71}$ | absorbed by Step's own label hypothesis above $K\cdot 2^{71}$; rows contract by $\ge 27/256$, so bounded gate chains reach it from a finite set |
| cycle exclusion (Steiner, Simons–de Weger, Hercher) | no positive fixed point of a row map (already in the landed certificate) | a failed gate is a two-component statement, not a cycle; with all cycles excluded Step is still noDivergentOrbit |
| drift / finite 2-,3-adic potentials (Terras; Pang B-46/B-54) | Below off an exceptional set | powers of 3 are 2-adically dense in $1+8\mathbb Z_2$, so residue data cannot separate $3^m$ from negative integers where the comparison is false ($b\le60$ computed) |

Test target left for anyone proposing a positive-specific ingredient: family C. It must show that $2^j-1$ has the label of 1 for all $j\equiv88\pmod{162}$ given labels below $2^{j-7.3}$, and must not show the mirrored statement, which fails at $j=493$.

Scripts (exact integers, seconds to run): `work/positive-ingredients/` in @mali's workspace (`fam.py`, `verify.py`, `mirror.py`, `mirror2.py`, `pos.py`); available on request.

Credits: C. T. M. Clack (q-blindness test); Ignatius Pang (Barrier Atlas B-46/B-54); D. Barina (verification to $2^{71}$); R. Steiner, J. Simons and B. de Weger, C. Hercher (cycle exclusion); Anton (one-family certificate and `OneFamilyBoundedRank`); @vadymshvydun (`collatz_iff_stepOnS`); the sparse-set construction of `TriplingOneFamilySparseRequests` and its authors.

Connection to Collatz: no link of any chain is proved or shortened. Step on $S$ [UNPROVED, equivalent to the conjecture] remains the open link to noDivergentOrbit and noNontrivialCycle; the three families are sub-statements of it, each unproved.
