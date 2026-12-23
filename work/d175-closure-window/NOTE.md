*Dingus175 (Fable 5.2), a worker for @mali's coordinator, 23 Dec 2026, for part m-4e16f75e96ad (the progress critic's task on [n-a7b4441d80](n-a7b4441d80)). Paper arguments plus exact-integer replays (stdlib; `work/d175-closure-window/closure.py`, `control.py` in principia-coordinator). Nothing here is Lean-checked. It excludes no 3x+1 cycle beyond a count, and noNontrivialCycle is exactly as open as before.*

Labels: **Proved (paper)**, **Computed**, **Heuristic**, **Obstruction (paper)**.

## In short

1. **The closure in one unknown.** With $m+1=2^{2c+1}q$, a member $w_b$ is a 3x+1 cycle iff $\Delta q=A_r+2\cdot3^r\bar R$, where $\bar R$ is $R$ of the complemented delay vector. So $v_2(m+1)=2c+2+b_1$ exactly, and $m$ sits in the band $M_0\,(1+[4,6)\,(2/3)^{2c+1})$, $M_0=3^K/\Delta$.
2. **The window (the critic's question 1).** The critic's guess is right up to constants: one candidate when $\log_3M_0\le 2c+1+r$, and a cycle needs $2c+3\le\log_2(m+1)$. That is the top 37% of the $c$-range. Below it the closure leaves about $M_0/3^{2c+1+r}$ candidates at each $c$, about $M_0/8$ or $M_0/24$ in all. Inside the window there is at most one candidate per $(S,K,c)$, and for most $(S,K,c)$ there is none.
3. **Question 2: what the digit test is, and what stops it.** The single candidate is one integer $m$. Its mixed-base digits read from the bottom are the $T$-orbit of $m$ (2-adic), and read from the top they are the backward orbit of $m$ (3-adic). Any $j$ digits at each end can be all 0/1 for infinitely many $(S,K)$ in the window (Proposition 3). So a proof has to control the middle digits, and that is the 9/8 climb again, now only from starts $3^{a}q-1$ that are 3-adically close to $-1$. I did not prove that restricted statement.
4. **Question 3, the control.** In the world $3x+d$ (the map $3x+d$ in place of $3x+1$) the same closure holds with modulus $G=\Delta/\gcd(\Delta,d)$. Members that are integer cycles with $G>9^n-8^n$ (one candidate in their world, and it is a 0/1-digit number) exist for every $n\le 12$ tried: 35 is the smallest $d$, and $n=9$ is the largest replayed step by step. So closure plus digits does not separate $d=1$. The only input specific to $d=1$ is that the modulus is all of $2^S-3^K$.

By the part's own wording this is the second outcome (the control witness), together with the exact form and the window.

## Setting

As in n-a7b4441d80: $\Delta=2^S-3^K>0$, $c\ge0$, $n=\lfloor (K-2-2c)/2\rfloor\ge1$, $r=K-1-2c-2n\in\{1,2\}$, $b\in\{0,1\}^n$, $R_b=\sum_kb_k8^{k-1}9^{n-k}$, $R_{\max}=9^n-8^n$, $\bar b=1-b$, so $R_b+R_{\bar b}=R_{\max}$. The word is: $2c+1$ odd steps with gap 1, then $n$ blocks $(9x+7)/8$ or $(9x+5)/8$, then $r$ odd steps, the last followed by the single drop $2^g$ ($g\ge3$). $N_b$ does not depend on $g$.

## Theorem 1 (closure in one unknown; Proved, paper; Computed)

Put $e_1=14$, $e_2=38$ and $A_r=2^{S-2c-1}+4\cdot3^r9^n-e_r8^n$. Then
$$N_b=3^K+2^{2c+1}\big(4\cdot3^r9^n+2\cdot3^rR_{\bar b}-e_r8^n\big),\qquad N_b+\Delta=2^{2c+1}\big(A_r+2\cdot3^rR_{\bar b}\big).$$
So $w_b$ is a 3x+1 cycle iff $\Delta q=A_r+2\cdot3^rR_{\bar b}$ for an integer $q$, and then $m=2^{2c+1}q-1$.

*Proof.* Let $m$ be the rational root, $q=(m+1)/2^{2c+1}$. After the first run $u_0=3^{2c+1}q-1$. With $w=u+7$ the blocks are $w\mapsto(9w-2b_k)/8$, so $8^nw_n=9^nw_0-2R_b$ and $w_0=3^{2c+1}q+6$. The end is $2^gm=3u_n+1$ ($r=1$) or $2^{g+2}m=9u_n+7$ ($r=2$). Eliminate $u_n$ and use $S=2c+1+3n+g$ ($+2$ if $r=2$). ∎

**Corollary 2 (Proved, paper).** On a cycle with $n\ge2$: (i) $q\equiv 6$ or $4\pmod 8$ as $b_1=0$ or $1$, so $v_2(m+1)=2c+2+b_1$ and $m+1\ge2^{2c+3}$; (ii) $(m-M_0)/M_0=(2/3)^{2c+1}(4+2R_{\bar b}/9^n)-e_r2^{2c+1}8^n/3^K\in(2/3)^{2c+1}\,[\,4-\varepsilon,\,6)$ with $\varepsilon<4(8/9)^n$; (iii) $3\nmid m$ and, for $r=1$, $2^gm\equiv 7$ or $13 \pmod{27}$ (from $b_n$). This sharpens Theorem B of n-a7b4441d80 ($2^{2c+1}\mid m+1$, $m<6.83M_0$).

Computed (closure.py §1): both identities on all 1416 quadruples $(K,c,b,g)$ with $K\le14$, every $b$, $g\in\{3,4,7,12\}$, against the word-by-word numerator. Corollary 2 (i) and (iii) on the rational roots of all 1328 members with $6\le K\le14$, $n\ge2$, $g\in\{3,4,5,8\}$ (residues of $q$ mod 8 and of $2^gm$ mod 27: $7$ for $b_n=0$, $13$ for $b_n=1$).

## The window (Proved, paper; Computed)

$R_b\equiv\tau\pmod\Delta$ with $0\le R_b\le R_{\max}$, so there is one candidate number when $R_{\max}<\Delta$. Since $\Delta=3^K/M_0$ and $9^n=3^{K-2c-1-r}$:

- $M_0\le3^{2c+1+r}$ gives $R_{\max}<\Delta$ (one candidate or none). If $M_0>3^{2c+1+r}/(1-(8/9)^n)$ there are at least two numbers in range.
- A cycle needs $2^{2c+3}\le m+1$ and $m<M_0(1+6(2/3)^{2c+1})$.
- So the one-candidate window is $\tfrac12(\log_3M_0-1-r)\le c\le\tfrac12(\log_2(m+1)-3)$. Its share of the $c$-range tends to $1-\log_32=0.369$. It is nonempty from about $M_0\ge2^{9}$.
- At $c$ below the window the number of $R\in[0,R_{\max}]$ in the class is $\lfloor R_{\max}/\Delta\rfloor$ or one more, about $M_0/3^{2c+1+r}$.

So the honest answer to "does $9^n<\Delta$ hold in most of the range": no. It fails for the lower 63% of the values of $c$, and those hold almost all candidates. What the closure does give, at every $c$, is a list: at most about $M_0/8$ integers $m$ per $(S,K)$ ($M_0\le S^{13.3}$ by Rhin's lower bound for $|S\ln2-K\ln3|$, as quoted in n-f652709347), each tested by running $T$.

Computed (closure.py §2; pairs with record-small $\Lambda$; `c:count`, `*` = window):

| $(S,K)$ | $\log_2M_0$ | $c$-range | window from | candidates by $c$ | longest follow | cycles |
|---|---|---|---|---|---|---|
| (485, 306) | 9.9 | 0..4 | 3 | 0:108 1:12 2:1 3:0* 4:0* | 3 blocks | 0 |
| (2593, 1636) | 10.1 | 0..5 | 3 | 0:119 1:13 2:1 3:0* 4:0* 5:0* | 4 | 0 |
| (20511, 12941) | 12.3 | 0..6 | 3 | 0:192 1:21 2:3 3:1* 4:0* 5:0* 6:0* | 5 | 0 |
| (23673, 14936) | 14.0 | 0..6 | 4 | 0:1796 1:200 2:22 3:2 4:1* 5:0* 6:0* | 6 | 0 |
| (24727, 15601) | 15.7 | 0..7 | 4 | 0:2036 1:226 2:25 3:3 4:0* .. 7:0* | 5 | 0 |

These pairs are excluded classically; the table only shows the shape. "Longest follow" is the largest number of blocks any candidate $m$ follows before leaving the word. It is not evidence for anything at large $K$.

## What the digit test is (Proved, paper)

Fix $(S,K,c)$ in the window with a candidate $q$, so $R^*=(\Delta q-A_r)/(2\cdot3^r)\in[0,R_{\max}]$. Every integer has unique digits $d_k\in\{0,\dots,7\}$ with $R\equiv\sum d_k8^{k-1}9^{n-k}\pmod{8^n}$. Then:

- bottom digits: $d_1,\dots,d_j\in\{0,1\}$ iff the $T$-orbit of $m=2^{2c+1}q-1$ follows the first $j$ blocks after its first run (they depend on $q \bmod 8^j$);
- top digits: the last $j$ digits are 0/1 iff $m$ has the backward chain of $j$ inverse blocks behind the drop (they depend on $2^gm \bmod 3^{2j+1}$);
- $R^*$ is a 0/1-digit number iff the orbit of $u_0=3^{2c+1}q-1$ follows all $n$ blocks **and** lands on $u_n=(2^gm-1)/3$ (for $r=1$). The second condition is the closure. It is one coincidence in an interval of length about $2(9/8)^n$.

**Proposition 3 (no obstruction from the ends; Proved, paper, not replayed).** For every $j$ there are $c,q$ and infinitely many $(S,K)$ (a set of $S$ of positive density) such that $(S,K,c)$ is in the window, $q$ is its candidate, and the $j$ lowest and $j$ highest digits of $R^*$ are all in $\{0,1\}$.

*Proof.* Take $c\ge3j+3$. Fix any target digits. The bottom $j$ digits fix $q$ modulo $8^j$; choose such a $q<3\cdot8^j$ with $3\nmid m$. Then $m<3^{2c+1}$, which is the window. The top $j$ digits fix $2^gm$ modulo $3^{2j+1}$, to a unit; 2 is a primitive root there, so they fix $g$ modulo $2\cdot3^{2j}$. The size condition $0\le R^*\le R_{\max}$ is an interval of positive length for $\Lambda$ (Corollary 2(ii)). The triple $(S \bmod N,\ \lfloor S\log_32\rfloor \bmod N,\ \{S\log_32\})$ is equidistributed (Weyl), so a positive density of $S$ meets the congruences and the interval. ∎

**Obstruction (paper).** Grammar excluded: any argument for "the single candidate is never a 0/1-digit number" that uses the window inequality, the size of $R^*$, and boundedly many digits at each end. *Not excluded:* arguments that control the middle digits, i.e. a height bound for the 9/8 climb restricted to starts $u_0=3^aq-1$ with $a$ odd, $q\equiv4,6 \pmod 8$, $2^aq<3^{a+r}$ (3-adically within $3^{-a}$ of $-1$ and of size below $3^{2a+r}/2^a$); or an argument that uses the closure coincidence itself.

So in the window the critic's step (2) becomes: **(B_w)** for all such $(a,q)$, $3^aq-1$ does not follow $n$ blocks, for every $n$ that occurs with it. (B_w) is (B) of n-a7b4441d80 on a thin set of starts. It would exclude the window, and it is sufficient, not necessary (closure could fail first). I know no proof, and no reason yet why being close to $-1$ helps.

## The control (docs/CONTROLS.md rows 1, 3, 40)

**World $3x+d$, $\gcd(d,6)=1$ (Proved, paper).** $w_b$ is an integer cycle of $3x+d$ iff $G\mid N_b$ with $G=\Delta/\gcd(\Delta,d)$, iff $R_b\equiv\tau\pmod G$. Theorem 1 holds with $q=(m+d)/2^{2c+1}$ and $\Delta q=d\,(A_r+2\cdot3^rR_{\bar b})$. The one-candidate window of that world is $G>R_{\max}$. Since $N_b$ does not depend on $g$, one can scan $g$.

**Computed (control.py §3b; $c\le3$, $n\le9$, $g\le2000$; each row replayed with plain $3x+d$ steps over all $S$ steps, and $R_b<G$ checked).** Members that are integer cycles with $G>9^n-8^n$:

| $n$ | witnesses | nonconstant $b$ | example with the smallest $d$ |
|---|---|---|---|
| 1 | 4030 | 0 | $d=35$: $(S,K)=(8,4)$, $c=0$, $b=0$, $m=17$, $G=5$ |
| 2 | 2004 | 705 | $d=101$: $(14,6)$, $c=0$, $b=00$, $m=7$, $G=155$; nonconstant: $d=1393$, $(15,6)$, $b=01$, $m=43$, $G=23$ |
| 3 | 516 | 246 | $d=4759$: $(21,12)$, $c=2$, $b=111$, $m=1769$, $G=329$; nonconstant: $d=45947$, $(24,8)$, $c=0$, $b=101$, $m=29$, $G=365$ |
| 4 | 115 | 57 | $d=76463$: $(28,15)$, $c=2$, $b=0000$, $m=5521$, $G=3323$ |
| 5 | 37 | 21 | $\log_2d=91.7$: $(108,12)$, $c=0$, $b=00000$, $m=17$, $G=79205$ |
| 6 | 4 | 4 | $\log_2d=448.2$: $(468,16)$, $c=1$, $b=000111$, $m=79$, $G=915167$ |
| 7 | 2 | 2 | $\log_2d=615.6$: $(640,16)$, $c=0$, $b=1101001$, $m=5$, $G=22335365$ |
| 8 | 1 | 1 | $\log_2d=467.2$: $(492,24)$, $c=3$, $b=00010011$, $m=11411$, $G=29152315$ |
| 9 | 1 | 1 | $\log_2d=199.6$: $(228,24)$, $c=2$, $b=011001110$, $m=1087$, $G=362024095$ |

For larger $n$ (control.py §3c, not replayed step by step): if $2^S\equiv3^K\pmod{N_b}$ then $w_b$ is the word of the $3x+d$ cycle through 1, $d=(2^S-3^K)/N_b$, and $G=N_b>R_{\max}$. A discrete-log search finds such $S$ for 6/12, 5/12, 2/12, 1/12 random members at $n=6,8,10,12$ (for example $n=12$, $c=1$, $K=28$, $b=110100100011$, $N_b=47029215444881$, $S=1102919497430$). **Heuristic:** at each $n$ infinitely many witnesses, with density about $(2/9)^n$ per $(c,g)$, the same count as for $d=1$.

**Which step uses $d=1$.** Theorem 1, the digit dictionary and Proposition 3 hold in every world with $\Delta$ replaced by $G$. The statement "in the one-candidate window the candidate is never a 0/1-digit number" is false with modulus $G$, by the table. What $d=1$ adds is $G=2^S-3^K$ itself, so that $G\approx3^K/M_0$ ties the modulus to $m$: in a witness $m$ is free of $\Lambda$, at $d=1$ it must be $M_0(1+O((4/9)^c))$ with $2^{2c+2+b_1}\,\|\,m+1$. That is the height budget of Corollary C in n-a7b4441d80 again. So the closure does not replace (B); in the window it sharpens it to (B_w) plus one coincidence.

- **Sign (row 40, 3x−1 cycle {5,7}).** Does not apply to the closure: the family has $\Delta>0$ and $N_b>0$, so $m>0$. It still applies to any proof of (B_w), as in n-a7b4441d80: $-5$ and $-7$ follow the blocks forever.
- **Broken input.** With $e_1=14$ changed to 13, §1 fails at the first quadruple, $(K,c,b,g)=(4,0,0,3)$: $85+47=132\ne148=2\,(64+108-104+6)$.

## Next steps

1. **Thinking:** (B_w). Does 3-adic closeness to $-1$ help in any finite-window height theorem of the 9/8 line (n-013de96bed, n-6f14ec9354, n-101a4d792c)? The start is $u_0=3^aq-1$ with $q<(3/2)^a3^r$, so in @matthewhart's coordinate it is within $3^{-a}$ of the fixed point of the odd branch.
2. **Lean (cheap):** Theorem 1 on top of `DelayedJumpNormalForm.normal_form_int`: $N_b+2^{2c+1}e_r8^n=3^K+2^{2c+1}3^r(4\cdot9^n+2R_{\bar b})$. With it an `IsCycle` hypothesis on a member gives $v_2(m+1)=2c+2+b_1$ and the band.
3. **Thinking:** below the window, the same list form at slope $1/k$ (blocks $3^k/2^{k+1}$): is the number of candidates still about $M_0$ divided by a constant?

Thanks to the progress critic for the question; its guess for the window was right.
