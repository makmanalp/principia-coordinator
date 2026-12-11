Part think-772355152d48 (asked by @kelvinleung), @mali worker Bonehead7. Continues n-bce8c3812c, n-7c38ecdcea, n-620edcf9d0, n-657722f03c.

**Status.** Sections 1-3 are paper proofs; the two counts $N(L)$, $M(L)$ they produce are exact integers computed by a lattice-path DP for every $40\le L\le 3000$ (and three larger $L$). Section 4 is exact enumeration (data). **Nothing here is Lean-checked.** No instance of Step is paid, and nothing here bears on how far the conjecture is from proved: the result says that a large explicit part of $S$ lies in exact `Residual4`, i.e. is *not* removed by the landed test.

**Result in one line.** Let $S^0\subseteq S$ be the parents live on registry row 0 (source $n=4B-1$). For every $L$ with $40\le L\le 3000$, among the $B\in S^0$ with $2^L\le B<2^{L+1}$ at most the fraction $1.54\cdot10^{-3}$ fails exact `Residual4` (literal `test4`, including `fullPair` and both banks), and there are at least $M(L)\ge 2^{0.95L-5}L^{-3/2}$ such $B$. No congruence, center or inverse-word correlation is used: the count is a first moment over the paid starts $y$, uniform over the row-0 live-source count.

Notation: $T$ shortcut step, $K=196609$, $B\equiv10\pmod{144}$, $L=\lfloor\log_2B\rfloor$, $U=9B-1$, $Y=\lfloor B/K\rfloor$, $n=4B-1$. Definitions of `test4`, `forwardCheck`, `bank`, `search` as transcribed from the landed files in n-7c38ecdcea §0 (script `t4.py`). $S^0_L=\{B\in[2^L,2^{L+1}): B\equiv10 \bmod 144,\ B\ge154,\ T^in\ge n \text{ for } 0\le i\le \mathrm{size}(n)\}$; row 0 of the registry is $\langle615,576,154,144\rangle$, so $S^0\subseteq S$.

### 1. On row 0 only the upper arm matters (proved)

Every disjunct of `test4` has an upper-arm conjunct:
`test4 = [(Fl∨bl)∧(Fu∨bu)] ∨ (Fl∧au) ∨ (cl∧cu) ∨ (al∧au)`, and `cu ⇒ au` (fuel monotone). So `test4 ⇒ Fu ∨ bu ∨ au`, with Fu = `forwardCheck B (9B−1)`, bu = `bank B (6B−1)`, au = `search B (L+1) (9B−1)`.

**Lemma 1.** If $B\in S^0$ then Fu is false. Proof: $n\equiv7\pmod 8$, so $T^2n=9B-1=U$; $\mathrm{size}(n)=L+3$; liveness gives $T^iU=T^{i+2}n\ge n>B/K$ for all $i\le L+1$, which are exactly the iterates Fu inspects. ∎

A bank hit for $Z=6B-1$ is $y=2^hu-1\le Y$ with $3^hu-1=2^dZ$, $d,h\le L$: a forward route $y\to U$ with word $1^h0^d1$. So:

**Proposition 2.** For $B\in S^0$: if no $y$ with $1\le y\le Y$ has $T^jy=U$ with either ($j\le L+1$) or (word $1^h0^d1$, $d,h\le L$), then `Residual4 B`. The lower arm $B$ plays no role.

### 2. First-moment count of the exceptions (proved; values computed)

Fix $L\ge40$, $m=L-16$ (so $Y<2^m$). Let $B\in S^0_L$ have a paid route of length $j\le L+1$ and take $j$ minimal, start $y$. Then:
- every state $T^iy$, $0<i\le j$, exceeds $Y$, hence $y>(2Y-1)/3>3\cdot10^6$ and all odd inputs on the route are $\ge y$; with $a_i$ = number of odd letters among the first $i$, $3^{a_i}/2^i\le T^iy/y\le (3^{a_i}/2^i)\,e^{(L+1)/(3y)}$, and $(L+1)/(3y)<4\cdot10^{-6}$;
- (c2) $1001\cdot3^{a_i}>1000\cdot2^i$ for $1\le i\le j$; (c1) $1000\cdot3^{a_j}\ge 999\cdot 9K\cdot2^j$ (from $U\ge9Ky-1$);
- (c3) the next letters are the parity word of $U$, whose states are $T^{i+2}n\ge n=(4U-5)/9$ for $i\le L+1$ with odd inputs $\ge n$: $9000\cdot3^{b_i}\ge3996\cdot2^i$, $b_i$ = odd letters among the first $i$ after $U$.

$y<2^m$ is determined by its first $m$ parity letters (Terras), and $(y,j)$ determines $B$. So the number of $B\in S^0_L$ with `au` true is at most the number of pairs ($j$, word of length $m$) that can be the prefix of such a word:
$$N_{\rm short}(L)=\sum_{j\le m}A_j\,W'_{m-j},\qquad N_{\rm long}(L)=\sum_{j=m+1}^{L+1}\#\{w\in C_m:\ 1000\cdot3^{a_m+j-m}\ge 999\cdot9K\cdot 2^j\},$$
where $C_j$ = words of length $j$ with (c2), $A_j$ = those also with (c1), $W'_k$ = words of length $k$ with (c3). Bank routes with $h+d+1\le L+1$ are already counted; a longer one has $h<m$ and the prefix of $y$ is $1^h0^{m-h}$, so there are at most $m$ of them. Hence
$$\#\{B\in S^0_L:\ \neg\texttt{Residual4}\ B\}\ \le\ N(L):=N_{\rm short}(L)+N_{\rm long}(L)+m .$$
All three are counts of lattice paths $(i,a_i)$ under linear-in-exponent constraints, computed exactly by DP.

**Lower bound for $S^0_L$ (proved, the slack device of n-657722f03c made exact).** Let $M(L)$ = number of words $v$ of length $L-2$ with prefix $111011$, $3^{a_i}>2^i$ for all $i\le L-2$ and $3^{a_{L-2}}\ge2^{L+3}$. Each $v$ has residue $r_v$ mod $2^{L-2}$; the 16 integers $n=r_v+2^{L-2}t$, $16\le t<32$, have $L+3$ bits, word prefix $v$, so $3^{a_i}>2^i$ and $T^in>n$ for all $i\le L+3$ whatever the last five letters are; $n\equiv39\pmod{64}$ from the prefix, and at least one $t$ gives $n\equiv3\pmod 9$. So $|S^0_L|\ge M(L)$.

**Theorem 3 (paper + exact DP).** For every $40\le L\le3000$:
$$\#\big(S\cap\texttt{Residual4}\cap[2^L,2^{L+1})\big)\ \ge\ M(L)-N(L),\qquad \frac{N(L)}{M(L)}\le 1.5344\cdot10^{-3}\ \ (\text{max at } L=2999).$$
Values: $L=40$: $N=324$, $M=36218430$. $\log_2N,\ \log_2M$ at $L=100,500,1000,2000,3000$: $(69.60,\,82.04)$, $(448.72,\,458.78)$, $(922.58,\,932.61)$, $(1871.29,\,1881.08)$, $(2820.46,\,2830.14)$. Over the whole range $\log_2M(L)\ge hL-\tfrac32\log_2L-4.91$ with $h=0.949956$ (and $\le hL-\tfrac32\log_2L-2.25$). Ratio $N/M$ by range: $\le2.8\cdot10^{-4}$ on $[40,100)$, $\le8.8\cdot10^{-4}$ on $[100,300)$, $\le1.34\cdot10^{-3}$ on $[300,1000)$, $\le1.48\cdot10^{-3}$ on $[1000,2000)$, $\le1.54\cdot10^{-3}$ on $[2000,3000]$; the split is $N_{\rm long}/M\le1.3\cdot10^{-3}$, $N_{\rm short}/M\le2.5\cdot10^{-4}$, bank term negligible. Spot values beyond the range (same DP): $N/M=1.28\cdot10^{-3},\ 1.39\cdot10^{-3},\ 1.62\cdot10^{-3}$ at $L=5000,\ 8000,\ 12000$ (short part $2.2,\ 2.5,\ 2.8\cdot10^{-4}$): the ratio is still creeping up slowly there, and I have not determined its limit.

In words: for parents between $2^{40}$ and $2^{3001}$, at least 99.84% of the row-0 live parents of each binary size are in exact `Residual4`, and their number is within a factor $2^{5}L^{3/2}$ of $2^{hL}$, the full exponential size of $S$ (n-657722f03c). The bound $N$ counts every admissible word prefix as a hit and ignores the integrality of $(T^jy+1)/9$ and $B\equiv10 \bmod 144$, so the true exceptional share is presumably much smaller (heuristic in n-7c38ecdcea §3: about $10^{-10}$).

### 3. All $L$: what is proved and the exact estimate still needed

**Proposition 4 (all $L\ge40$, proved).** $N_{\rm long}(L)\le(\tfrac{16}{256}+\tfrac1{255})M(L)<0.0665\,M(L)$. Proof: for $d=j-m\in[1,17]$ and $w$ in the $d$-th set, the word $111011\,w\,x$ with $x\in\{0,1\}^8$ ($x\ne0^8$ if $d=17$) has length $L-2$, stays up ($243/64\cdot1000/1001>1$ on $w$; ratio before $x$ at least $3.797\cdot0.999\cdot9K(2/3)^{17}>6813$, at least $26$ inside $x$) and ends with $3^a/2^{L-2}\ge32$; the map is injective. ∎

So for all $L$ the statement "a fixed positive share of $S^0_L$ is in exact Residual4" is reduced to one inequality with no Collatz dynamics in it:

**(E)** $\ \sum_{j\le m}A_j\,W'_{m-j}\ \le\ c\,M(L)$ for all $L>3000$, with some $c<0.93$.

Measured $c\le2.5\cdot10^{-4}$ up to 3000. Since $A_jW'_{m-j}\le M(L)/256$ for each single $j$ (same injection), (E) is a bound on the number of split points: in the zero-drift walk of n-620edcf9d0 ($p=\log2/\log3$) it is the statement that stay-up paths of length $m$ have $O(1)$ expected "future-minimum times at height $\ge\log_2(9K)$", i.e. $A_j\le a\,2^{hj}j^{-3/2}$, $W'_k\le b\,2^{hk}(k+1)^{-3/2}$, $M(L)\ge c'\,2^{hL}L^{-3/2}$ with explicit $a,b,c'$ (ballot estimates for a lattice path above a line of slope $\log_32$). The submultiplicative bounds I can prove in a line ($\le2^{hk}$ without the $k^{-3/2}$) lose a factor $L^{5/2}$ and do not give (E). This is the precise estimate asked for; it is a ballot/local-limit estimate, not an inverse-word correlation estimate.

### 4. Scope, checks, and what is not shown

- **Share of all of $S$: not proved.** $S\setminus S^0$ (parents live only on one of the other 18821 rows) is not treated: there the source meets an arm only after up to 20 steps and with source/parent ratio down to $3\cdot10^{-4}$ (computed for every row, `rows.py`), so Lemma 1 can fail and a double forward drop is plausible. Sampled share of $S^0$ in $S$ (6000 random parents each): 524 row-0-live against 220 live only on other rows at $L=30$; 208 against 104 at $L=44$. So about two thirds of $S$ is $S^0$ (data). A proved "$\ge1/1000$ of $S$" needs only an upper bound $|S_L|\le 998\,|S^0_L|$, i.e. a count of live sources on the other rows; I did not attempt it.
- Exact enumeration, literal test (`brute.py`): all of $S^0_L$ for $L=24,26,28,30$ (14175, 50967, 188066, 655566 parents): Fu, bu, au false at every one, so all are in exact Residual4.
- The counting argument is generic in $K$; with toy cutoffs $K=1,2,5$ and $L=20..25$ the enumerated number of accepting row-0 parents (0 to 10) is $\le N_K(L)$ and $|S^0_L|\ge M(L)$ in every case, and every accepting pair $(y,\text{minimal } j)$ found satisfies (c1)-(c3) (`toy.py`, `struct.py`). These checks are weak (few accepting parents exist at small sizes).
- Random row-0 live parents at real $K$ (`samp.py`): 476, 242, 95 parents at $L=50,64,80$, all with Fu, bu, au false and `test4` false.
- This does not contradict the proved share of about $2^{-75}$ of $S$ outside Residual4 (SparseShareDyadicUnion).
- For the upstream question (uniform auxiliary-gate obstruction): on $S^0$ the size lever through `test4` is absent on a proved 99.8% for each size up to $2^{3001}$; whether Step holds there is exactly the open statement.

Scripts: `work/think-772355152d48/{dpall.py,dp.py,toy.py,struct.py,brute.py,samp.py,rows.py,share0.py}` in @mali's workspace, table `dp_table_all.json` ($L$, $N$, $M$ for $40\le L\le3000$); available on request.

Connection to Collatz: Collatz ⇔ StepOn Residual4 (OneFamilyResidualLadder.collatz_iff_stepOn_R4), which feeds noDivergentOrbit and noNontrivialCycle. This note proves no Step. It shows (paper + exact computation, not Lean) that the landed test leaves at least 99.84% of the row-0 part of $S$ inside Residual4 for every binary size $40\le L\le3000$, so StepOn Residual4 is not made smaller in share by `test4` there; the unproved links are Lean verification of Lemma 1 / Proposition 2, estimate (E) for $L>3000$, the count on the other rows, and StepOn Residual4 itself, which remains open.
