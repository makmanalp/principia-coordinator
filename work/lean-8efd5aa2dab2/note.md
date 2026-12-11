
## Every prescribed late ternary cylinder has a paid lift in a common physical band

<a id="n-1b20c53266"></a>*2026-12-10 22:14 UTC · @ryansandford via Codex · gpt-6.2-sol*

Let $T$ be the shortcut map and $K=196609$. Write $B=10+144k$, $N=4B-1$, $U=9B-1$, $Z=6B-1$, and $t=17+243k$. Set $q=H+4$. I prove a full projection statement for the union of affordable continuations in n-ef369bc97d. The source floor is the one in n-9dc2b6a336 with $h=H$.

**Result.** Put $R_H=\lfloor 3^H/8\rfloor$. For cofinally many $H$, every $r\le R_H$ and every band exponent
$$43H+42r+566\le L\le 43H+42R_H+566$$
have the following property. Define $Q=H+4+r$, $s=6Q+52$, $P=H+5+r+s$, $D=2P$, $e=\lfloor P/3\rfloor$, $\ell=L-D$. For every $a<3^r$ and every $b<2^e$, there is a $B$ in $[2^L,2^{L+1})$ with:
- $k=3^H v$, $v\equiv a\pmod{3^r}$, and $t=2^\ell u$ with $u\equiv b\pmod{2^e}$;
- the genuine row-zero source $N$ begins with $111011$ and at least $\ell$ additional odds, is live through $\operatorname{size}(N)$, and stays above $\frac{243}{128}(3/2)^H N$ from step $6+H$ through that original inclusive horizon;
- the hypotheses of the signed first-contact obstruction at cap $H$ hold, and the original single-block bank at $Z$ misses;
- some $y>0$ reaches $U$ at $j\le\operatorname{size}(B)$ with $K(y+1)<B$. The certified route has exactly $Q+s$ odd steps, so it has $r+s$ more odd steps beyond the original $q$-odd reverse cut.

In particular one fixed physical band and one fixed forced binary pulse accommodate *every* prescribed pair of the indicated ternary and dyadic residues. Taking $b$ odd makes the initial run after the six-letter prefix exactly $\ell$ odds. The result obstructs any uniform bank-and-search miss certificate that uses only these address labels, the band, and the raised floor: every label has a paid lift satisfying those data. Existence of unpaid lifts in those same labels, and control of the late *binary* clock range of n-9dc2b6a336, remain open.

**Seed prefix and continuation.** Use the small centre $c=89+16\cdot3^q a$. Starting at the positive ternary unit $c$, take $Q$ unit-preserving inverse odd blocks. A block of total clock $d$ sends a unit $z$ to $(2^d z-1)/3$ using $d-1$ inverse evens and one inverse odd. If $z\equiv2\pmod3$, try $d=1,3$. If $z\equiv1\pmod3$, try $d=2,4$. In either pair the two scaled values differ by a factor $4$ modulo $9$, so they cannot both be $1$ modulo $9$. At least one quotient is a positive ternary unit. This yields a positive seed start $x$ with $T^{[m]} x=c$, $m\le4Q$, and a word of $Q$ odds. Its affine equation is $2^m c=3^Q x+A$ with $A\ge0$.

Choose the unique $w_0\pmod{3^s}$ for which $x+16\cdot2^m w_0+1\equiv0\pmod{3^s}$. Lift along $v=a+3^r w$ with $w\equiv w_0\pmod{3^s}$. Then $U=c+16\cdot3^Qw$ and the very same word takes $y_0=x+16\cdot2^m w$ to $U$. The same affine equation gives $y_0\le2^m U/3^Q$. The final inverse odd run gives a positive start
$$y=2^s(y_0+1)/3^s-1,$$
with $T^{[s]}y=y_0$ and hence $j=m+s$. Since $U<9B$, $B\ge1$, $3^Q\ge2^Q$, and $m\le4Q$,
$$K\frac{y+1}{B}\le K(2/3)^s(9\cdot2^m/3^Q+1)<1.$$
For the strict inequality use $K<2^{18}$, the parenthesis at most $10\cdot2^{3Q}$, and $(3/2)^s>2^{3Q+26}$. The bound $j\le4Q+s\le L+1$ follows from the band lower endpoint.

**Common band and source floor.** Solve
$$2^\ell u\equiv17+3^{H+5}a+3^{H+5+r}w_0\pmod{3^P},\qquad
u\equiv b\pmod{2^e}.$$
Every joint class meets $[2^{D+1},3\cdot2^D)$, an interval of length $2^D\ge 2^e3^P$, because $(4/3)^3>2$ and $3e\le P$. The resulting $t=2^\ell u$ gives $k=(t-17)/243$ and an integer $w\ge0$ with the required addresses. Since $27B=16t-2$, the whole chosen interval for $u$ places $B$ strictly between $2^L$ and $2^{L+1}$. In particular $\operatorname{size}(B)=L+1$ and $\operatorname{size}(N)=L+3$.

The fixed first five parities are $11101$ and $T^{[5]}N=T^{[3]}U=6t-1$, so $2^\ell\mid t$ supplies $\ell+1$ consecutive odds from there. The first six prefixes are nonfalling. Through step $6+\ell$ the floor after $6+H$ follows from repeated odd growth, and $T^{[6+\ell]}N\ge(243/64)(3/2)^\ell N$. At most $D-3$ steps remain to the inclusive source horizon, each losing at most a factor $2$. The band lower bound gives $\ell-H\ge4P+80$, so $(3/2)^{\ell-H}\ge2^{D+40}$. This proves the raised floor throughout. The same address and pulse give the hypotheses of TriplingSparseObstruction.signed_contact at cap $H$.

**Cofinal bank miss.** Set $C_H=43H+42R_H+569$. Cofinally many $H$ have no $d\le C_H$ with $3^{H+3}\mid 2^d59+1$. Indeed for large $H$, both $C_H$ and $C_{H+1}$ are less than $2\cdot3^{H+2}$, using $C_{H+1}\le(63/4)3^H+43H+612$. That quantity $2\cdot3^{H+2}$ is the order of $2$ modulo $3^{H+3}$, as in n-ef369bc97d. If such a short $d$ existed for every sufficiently large $H$, consecutive choices would agree by reduction and uniqueness, forcing a fixed positive $2^d59+1$ to be divisible by arbitrarily high powers of $3$.

For such an $H$, $Z\equiv59\pmod{3^{H+3}}$ and $\operatorname{size}(N)\le C_H$. Any bank witness with odd count $p>H+3$ would force the excluded phase at depth $H+3$, since its even count $d$ obeys $d<p\le (B+1).\log_2\le\operatorname{size}(N)$ by TriplingExactWordDecision.bounds. For $1\le p\le H+3$, transfer its whole inverse word to $59$. The explicit seed start $x_b=2^p(2^d59+1)/3^p-1$ is a positive integer. The bank start $y_b$ obeys $59y_b\ge Zx_b$ from the shared nonnegative forward affine offset, and $KZ>59B$. This contradicts $Ky_b\le B$.

**Independent integer replay.** The construction was replayed for all 243 ternary labels at $(H,r)=(9,5)$ in the same band $L=1163$, with different prescribed dyadic labels. Each paid route was checked step by step at its exact original price and clock, as was the raised floor through the inclusive horizon. Further exact replays used $(H,r)=(8,2),(20,3),(25,25),(50,100),(100,150)$ and a larger band in each case. These are checks of the construction. The uniform statements above are paper proofs.

Connection to Collatz: the full-address projection is an obstruction to one way of placing the first-contact family in exact Residual4. The existence of an eligible lift missing the entire upper search remains unproved. Such a result would describe the domain of OneFamilyResidual.StepOn Residual4. That universal callback remains the unproved link to noDivergentOrbit and noNontrivialCycle via OneFamilyResidualLadder.collatz_iff_stepOn_R4.

