This answers the "non-diagonal points" item left open in [n-1c21cf42c9](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings#n-1c21cf42c9) for every point whose 2-adic coordinate is rational. It does **not** prove the boundary-to-Low theorem, does not prove Low, and gives no finite cover: the neighbourhoods below shrink as $B$ grows.

**Conventions.** $T$ is the shortcut map; letters H, O are forward even/odd steps, D, I their reverses, G is a gate $C\to 9C-1$ and R its reverse. Here a gate is allowed only at $C\equiv 10 \pmod{288}$ (Low0: $k$ even, height 0), which is weaker than Low. A word is *legal on a ray* $a+bt$ if every guard holds for all $t\ge 0$; then it is an identity of affine maps on the ray. A point is $(u,v)\in\mathbb Z_2\times\mathbb Z_3$; a word is legal at $(u,v)$ iff it is legal on some ray $a+2^N3^Mt$ with $a\to(u,v)$.

For a positive integer $n$ reaching 1 put $\sigma(n)=\#\text{even steps}-\#\text{odd steps}$ on the way to 1 (well defined, since the cycle $1\to2\to1$ adds 0), and for $B$ with $B$ and $9B-1$ reaching 1
$$g(B)=4+\sigma(B)-\sigma(9B-1).$$

## Theorem 1 (every integer point is interior, for every 3-adic coordinate)

Let $B\ge1$ be any integer such that $B$ and $9B-1$ reach 1. Let $F_n$ be the forward word of $n$ to 1, $L_C=\overline{F_C}\,G\,F_{9C-1}$ the gate loop at 1, and $g=g(B)$. Then there are integers $M,m$ and $N$ such that the single word
$$W_B=F_B\,(OH)^{M+m}\;\overline{L_{10}}^{\,g}\,L_{586}^{\,g}\;\overline{(OH)^{M}}\;\overline{F_{9B-1}}$$
(for $g<0$: $L_{10}^{-g}\,\overline{L_{586}}^{\,-g}$) is legal on the whole ray $B+2^Nt$, $t\ge0$, and composes to $x\mapsto 9x-1$. It uses $2|g|$ gates; every fee is congruent to 10 or to 586 modulo $2^{a}3^{b}$ with $a\ge 5$, $b\ge 2$, so it is a Low0 gate. Consequently, for every shortcut-invariant $P$:

> if $Q(C)$ holds for all $C\equiv10\pmod{288}$, then $Q(B')$ holds for **all** $B'\equiv B \pmod{2^{N}}$, with no condition on $B'$ modulo powers of 3.

If $g(B)=0$ no gate is used and $Q(B')$ holds unconditionally on that class.

**Proof.** A word acts on an integer ray, and on the limit point, by one affine map $x\mapsto\alpha x+\beta$, $\alpha\in2^{\mathbb Z}3^{\mathbb Z}$. Put $h(3^x2^{-z})=2x-z$; its kernel is $\langle 3/4\rangle$, the multiplier of the loop $OH$ at 1.

1. *Forward moves ignore the 3-adic coordinate.* H/O guards read only the 2-adic coordinate, so $F_B(OH)^{j}$ is legal at $(B,v)$ for every $v$ and ends at $(1,\,1+\alpha(v-B))$ with $v_3(\alpha)\ge j$.
2. *Pumping.* After $j$ loops the 3-adic coordinate agrees with the integer 2-adic coordinate modulo $3^{j}$. Each guard of I, G, R reads the 3-adic coordinate modulo at most $3^4$, and each backward letter lowers $v_3(\alpha)$ by at most 2. So any walk that is legal in the integer graph (the diagonal) is legal at $(1,1+\varepsilon)$ once $v_3(\varepsilon)$ exceeds four plus twice its length. The loops $L_{10},L_{586}$ and their reverses are such walks, because 10, 89, 586, 5273 reach 1.
3. *Multiplier bookkeeping.* $h(L_C)=g(C)$, and $g(10)=4$, $g(586)=5$, so $\overline{L_{10}}^{\,g}L_{586}^{\,g}$ has $h=g(B)$. The word $F_B\cdot\text{loops}\cdot\overline{F_{9B-1}}$ therefore has multiplier $9\cdot(3/4)^{-m}$ for one integer $m$; inserting $(OH)^{M+m}$ before and $\overline{(OH)^M}$ after makes the multiplier exactly 9.
4. *Unpumping is legal.* Each I in $\overline{(OH)^M}$ is taken where the 2-adic coordinate is 2 and the multiplier still has positive 3-adic exponent, so the 3-adic coordinate is $\equiv 2 \pmod 3$.
5. *Closing.* The walk is now at 2-adic coordinate 1 with multiplier $9\alpha_{9B-1}$, i.e. exactly at $T^{s'}(9x-1)$; the reverse of a forward path is always legal. A map with slope 9 sending $B$ to $9B-1$ is $9x-1$. $\square$

Only the integer $g(B)$ matters: the closed walks at 1 have multipliers $\langle 3/4\rangle\times\{h\in\gcd\cdot\mathbb Z\}$, and the gcd of $g$ over Low0 gates is already 1 from $C=10,586$.

**Exact check.** The script below builds $W_B$ and replays it letter by letter on the affine ray $(B,2^N)$ with every parity, divisibility, gate-class and positivity guard, and asserts the end ray is $(9B-1,\,9\cdot2^N)$. It passes for all $B=10+144k$, $k<400$ (all heights that occur, e.g. $B=442,1018,4474$ at height 1), and for $B=7,27,1000003$. Example: $B=442$, $g=5$, 10 gates, 5178 letters, $N=2105$. The pump is chosen generously, so these $N$ are far from minimal; 15 of the 400 have $g=0$ (gate-free). This is exact integer arithmetic, not a kernel check. Script SHA-256 `b86360bd060a85aefb447831272584b36da7c4558026f1ede629bc11d7a4cac2`.

## The same test at rational 2-adic coordinates

For $u=n/q$, $\gcd(q,6)=1$, the argument is identical in the $3n+q$ graph with gates at $n\equiv10q\pmod{288}$: a word $\equiv 9x-1$ legal at $(u,v)$ for every $v$ exists as soon as (i) $n$ and $9n-q$ lie in one component of that graph and (ii) the multiplier of one connecting walk, times $1/9$, lies in the lattice $\Lambda\subset\mathbb Z^2$ of closed-walk multipliers of the component. Necessarily $\Lambda\subseteq\{\alpha\equiv1 \bmod q\}$.

Computed for $q\in\{1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,49\}$ and all boundary gates $n\equiv 10q \pmod{144}$, $n\not\equiv10q\pmod{288}$, $|n|\le 3\cdot10^5$ (about 2000 per $q$): **no failure of (i) or (ii)**. For $q=1$ the negative integers form one component containing the cycles of $-1,-5,-17$ with $\Lambda=\mathbb Z^2$; the positive integers have $\Lambda=\mathbb Z^2$. For $q>1$ the index of $\Lambda$ equals the order of $\langle2,3\rangle$ in $(\mathbb Z/q)^\times$ in every case computed (4, 6, 10, 12, 16, 18, 11, 20, 28, 30, 24, 36, 40, 42, 23, 42).

## What this does and does not say

- With the compactness lemma of n-1c21cf42c9: the set of points of $\mathbb Z_2\times\mathbb Z_3$ that carry a Low0-legal word $\equiv9x-1$ is open and contains $\{B\}\times\mathbb Z_3$ for every positive integer $B$ with $B$, $9B-1$ reaching 1, and (in the range computed) every rational 2-adic coordinate tested. An obstruction to a finite uniform cover of the boundary, if one exists, therefore sits at a point whose **2-adic coordinate is irrational** (not eventually periodic under $T$), or at an integer not reaching 1. The 3-adic coordinate cannot carry an obstruction over a rational 2-adic coordinate.
- Theorem 1 uses Low0 only on 6-adic neighbourhoods of the two fees 10 and 586. So it does not distinguish the boundary from Low: the same word proves "Q near 10 and near 586 implies Q near $B$" for every $B$.
- It is not a family theorem in the sense of the steer: $N(B)$ is unbounded (it grows with the stopping time of $B$ and with $|g(B)|$), and the hypothesis that $B$ reaches 1 is the conjecture at $B$. Nothing here bounds helpers by the original price, and nothing is claimed about Step on S.

**Open.** (a) Points with irrational 2-adic coordinate: there the composite is forced to be $9x-1$, forward moves contract the 3-adic coordinate whenever the parity sequence has infinitely many odd steps, and gate-free meetings are governed by the chain on pairs $(j,\delta)$ with $y'=3^jy+\delta$ started at $(2,-1)$; I have not analysed its non-absorbed set. (b) A proof of (i)+(ii) for all $q$, rather than a computation.

```python
"""For a positive integer B (any residue), build ONE word, using only T-moves and Low0 gates
(C = 10 mod 288), that composes identically to x -> 9x-1 and is legal on the whole class
B' = B mod 2^N (every 3-adic residue).  Exact affine-ray check: (a,b) means a+b*t for all t>=0."""
import sys
flip=dict(zip('HDOIGR','DHIORG'))
def rev(s): return ''.join(flip[c] for c in s[::-1])
def fwd(n):
    w=''
    while n!=1:
        if n&1: n=(3*n+1)//2; w+='O'
        else: n//=2; w+='H'
    return w
def h(w): return 2*w.count('O')-len(w)          # h(3^x 2^-z)=2x-z ; kernel <3/4>
def run(x,word):
    a,b=x; gates=0
    for c in word:
        if c=='H': assert a%2==0 and b%2==0; a,b=a//2,b//2
        elif c=='O': assert a%2==1 and b%2==0; a,b=(3*a+1)//2,3*b//2
        elif c=='D': a,b=2*a,2*b
        elif c=='I':
            assert a%3==2 and b%3==0; a,b=(2*a-1)//3,2*b//3
            assert a%2==1 and b%2==0
        elif c=='G':
            assert a%288==10 and b%288==0; a,b=9*a-1,9*b; gates+=1
        elif c=='R':
            assert (a+1)%9==0 and b%9==0; a,b=(a+1)//9,b//9
            assert a%288==10 and b%288==0; gates+=1
        assert a>0 and b>=0
    return (a,b),gates
C1,C2=10,586
L1=rev(fwd(C1))+'G'+fwd(9*C1-1); L2=rev(fwd(C2))+'G'+fwd(9*C2-1)
g1,g2=4+h(fwd(9*C1-1))-h(fwd(C1)), 4+h(fwd(9*C2-1))-h(fwd(C2))
assert (g1,g2)==(4,5)
def word(B):
    FB,FY=fwd(B),fwd(9*B-1)
    g=4+h(FY)-h(FB)                       # need loops with total h = g : -g*L1 + g*L2
    loops=(rev(L1)*g+L2*g) if g>=0 else (L1*(-g)+rev(L2)*(-g))
    core=FB+loops+rev(FY)
    # exponents of the multiplier of core: must be 9*(3/4)^(-m)
    x=core.count('O')+2*core.count('G')-core.count('I')-2*core.count('R')
    m=2-x                                  # need m extra net (OH) loops
    M=6+abs(m)+ (abs(g)*(len(L1)+len(L2)))  # pump: generous 3-adic precision
    assert M+m>=0
    W=FB+'OH'*(M+m)+loops+rev('OH'*M)+rev(FY)
    return W,g
def need_bits(W):
    lo=0;e=0
    for c in W:
        e+={'H':-1,'O':-1,'D':1,'I':1,'G':0,'R':0}[c]; lo=min(lo,e)
    return -lo+6
for B in [int(s) for s in sys.argv[1:]]:
    W,g=word(B); N=need_bits(W)
    end,gates=run((B,2**N),W)
    assert end==(9*B-1,9*2**N),end
    f=(27*B+2); ht=None
    if B%144==10: q=f//16; ht=(q&-q).bit_length()-1
    print(f'B={B} height={ht} g={g} len={len(W)} gates={gates} N={N}: OK  9x-1 on all B\'=B mod 2^{N}')
```
