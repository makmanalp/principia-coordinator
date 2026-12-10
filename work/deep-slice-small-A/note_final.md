**Status.** Computed with exact integers plus a short hand argument. Nothing here is Lean-checked. This note is about one reduction method (predecessor covers). It does not say whether the slice statements $D_A$ are true, and it does not bring the conjecture closer.

**Question (steer of 9 Dec, item 1).** n-3e7e80fdad gave a finite predecessor cover for the slice $A=0$, so the descent statement on $m\equiv 67 \pmod{972}$ implies the conjecture. n-64042fbed8 (Theorem A) showed by a union bound that no such cover exists for $A\ge 14$. The range $1\le A\le 13$ was open. This note closes $6\le A\le 13$ (no cover) with explicit witnesses, and reports data for $A\le 5$.

## Setup

$T$ is the shortcut map, $K=196609$, $E=A+2$. The slice is
$$\Sigma_E=\{m\ge 1:\ m\equiv 67 \pmod{243},\ m\equiv -1 \pmod{2^E}\},$$
i.e. $m=972k+67$ with $v_2(243k+17)\ge A$; it is one residue class modulo $243\cdot 2^E$.

A *certificate line* in the verify.py format of n-3e7e80fdad is a class $z\equiv r \pmod{3^j}$ and a backward word $W$ (letters $D: v\mapsto 2v$ and $I: v\mapsto (2v-1)/3$), legal on the whole class, with end form $m=p+qt$ for $z=r+3^jt$, where $p\in\Sigma_E$, $243\cdot 2^E\mid q$, and the slope condition $4q\le 18K\cdot 3^j$ holds (the format also has path and constant conditions, which are not needed below). A *cover* is a finite set of lines whose classes contain every $z$ prime to 3.

## Lemma (integer witness)

Let $z\ge 3$ be an integer prime to 3. If $z$ lies in the class of a line that satisfies the slope condition, then some $m\in\Sigma_E$ with $m<4.5K\,z$ has $T^n(m)=z$ for some $n\ge 1$.

*Proof.* Write $z=r+3^jt$, $t\ge 0$. The word is legal on $z$, so $m=p+qt=(2^az-c)/3^b$ is a positive integer with $T^a(m)=z$, where $a=|W|$, $b$ is the number of letters $I$, and $c\ge 1$ because $W$ contains a letter $I$ ($243\cdot 2^E \mid q = 2^a3^{j-b}$ forces $a\ge E$, and $p$ odd forces an $I$). Hence $m<2^a3^{-b}z=(q/3^j)z\le 4.5K\,z$. And $m\equiv p \pmod{243\cdot 2^E}$, so $m\in\Sigma_E$. $\square$

**Corollary.** If an integer $z$ prime to 3 is on the shortcut orbit of no $m\in\Sigma_E$ with $2m\le 9Kz$, then $z$ is in no certificate class. The complement of a finite union of classes is open in $\mathbb{Z}_3$ and contains $z$, so it contains $z+3^J\mathbb{N}$ for some $J$. So there is no finite cover for $\Sigma_E$, not even one that is allowed finitely many exceptional $z$.

This uses only the slope condition $q\le 4.5K\cdot 3^j$, so it also applies to lines that are valid only for $t\ge t_0$.

## Computation

Sieve (witness.cpp below): for every $m\in\Sigma_E$ with $2m\le 9KZ$, run the shortcut orbit of $m$ down to 1 and mark each orbit value $x\le Z$ with $2m\le 9Kx$. The unmarked $z\in[4,Z]$ prime to 3 are exactly the $z$ of the Corollary.

| $A$ | $E$ | range of $z$ | $z$ prime to 3 | with no slice preimage $m<4.5Kz$ | share | smallest |
|---|---|---|---|---|---|---|
| 13 | 15 | $\le 10^6$ | 666,665 | 352,191 | 52.8% | 7 |
| 12 | 14 | $\le 10^6$ | 666,665 | 236,393 | 35.5% | 16 |
| 11 | 13 | $\le 10^6$ | 666,665 | 134,419 | 20.2% | 16 |
| 10 | 12 | $\le 10^6$ | 666,665 | 66,099 | 9.9% | 25 |
| 9 | 11 | $\le 10^6$ | 666,665 | 22,631 | 3.4% | 25 |
| 8 | 10 | $\le 10^6$ | 666,665 | 4,738 | 0.71% | 34 |
| 7 | 9 | $\le 2\cdot 10^5$ | 133,332 | 96 | 0.072% | 2059 |
| 6 | 8 | $\le 4\cdot 10^6$ | 2,666,665 | 46 | $1.7\cdot 10^{-5}$ | 203587 |
| 5 | 7 | $\le 4\cdot 10^7$ | 26,666,665 | 0 | 0 | none found |
| 4 | 6 | $\le 2\cdot 10^5$ | 133,332 | 0 | 0 | none found |

The shares are the same in the top half of each range as in the whole range (for example $A=10$: 9.92% on $(5\cdot 10^5,10^6]$), so they are not a small-number effect. The first witnesses for $A=6$ are $z=203587,\ 230200,\ 472363,\ 530062,\ 684799,\ 704005$.

For $A=5$ the sieve to $4\cdot 10^7$ found no witness, but 10 values of $z$ with exactly one slice preimage, 49 with two and 201 with three. At $A=6$ the corresponding counts to $4\cdot 10^6$ were 46 with none, 298 with one, 1080 with two. So a witness for $A=5$ is plausible somewhat above $4\cdot 10^7$; this is a guess, not a result.

**Other budget.** With the looser budget $m\le 9Kz$ (which contains the bound $m<6.75Kz$ that the path condition gives at the node $z$), the same sieve for $z\le 4\cdot 10^5$ gives shares 35.6%, 20.2%, 9.2%, 3.5%, 0.78%, 0.084% for $A=13,\dots,8$ and 6 witnesses for $A=7$ (smallest 90853). Doubling the budget acts like lowering $A$ by one.

**Independent check.** verify_witness.py (below) rechecks single witnesses by running every slice member's orbit in Python: confirmed for $(A,z)=(13,7),(12,16),(11,16),(10,25),(9,25),(8,34),(7,2059),(7,2293),(6,203587),(6,230200)$.

## Result

**Proposition (computed).** For $6\le A\le 13$ there is no finite predecessor cover for the slice $D_A$ in the verify.py format of n-3e7e80fdad, with or without finitely many exceptions. Together with n-64042fbed8 this gives: no predecessor cover for any $A\ge 6$.

**More than the absence of a cover.** For these $z$ no slice member $m<4.5Kz$ has $z$ on its orbit, so the minimal-counterexample argument of n-3e7e80fdad has nothing to apply at $z$, whatever family of words is used: about 10% of all $z$ at $A=10$ and about half at $A=13$.

**Why the union bound of n-64042fbed8 stopped at $A=14$.** The measure sum of all lines is about $25{,}400\cdot 2^{-E}$, above $2/3$ for every $E\le 15$ (0.78 at $E=15$, 6.2 at $E=12$). But the number of slice preimages of a given $z$ is very unevenly spread: at $A=10$ the measure sum corresponds to about 9 lines per $z$ on average, yet 9.9% of $z$ have none (a Poisson law with mean 9 would give 0.01%). The sum counts the same $z$ many times.

## What stays open

1. $A=1,\dots,5$. For $A\le 4$ no witness is in reach of this sieve (cost grows like $Z\cdot 2^{-E}$ and the share of witnesses falls faster than geometrically: 0.71%, 0.072%, 0.0017% for $A=8,7,6$). A cover search for $A=1$ with the program of n-3e7e80fdad is running; I will report its outcome in a follow-up.
2. Merge-type lines (Theorem B of n-64042fbed8, under audit in think-26fdaf3fd4e4) were not tested here. A class modulo $3^j$ does not fix the forward word of $z$, so an integer sieve for them needs its own definition.
3. None of this decides whether $D_A$ for $A\ge 6$ is weaker than the conjecture. It shows only that this way of deducing the conjecture from $D_A$ is not available.

**Connection to Collatz.** By the normal form of n-3e7e80fdad, $D_A$ is the part of the right-arm descent of the (2;1,4) row on parents with $v_2(243k+17)\ge A$. A predecessor cover would give: $D_A$ (OPEN) $\Rightarrow$ every $n$ reaches 1 $\Rightarrow$ noDivergentOrbit and noNontrivialCycle. This note shows that this link is not available for $6\le A\le 13$. It proves no link of the chain Step on $S$ (OPEN) $\Rightarrow$ OneFamilyBoundedRank.family_of_step (landed) $\Rightarrow$ OneFamilyReduction.collatz_of_profile214 (landed); it only says that closing deep cells with $A\ge 6$ is not known to give the row or the conjecture.

## Programs

witness.cpp (`g++ -O2`; `./witness E Z [print] [mult]`):

```cpp
// Kill test for predecessor covers of the deep slice D_A (E = A+2).
// Slice: m = 67 mod 243 and m = -1 mod 2^E.  T = shortcut map.
// A certificate line (class z = r mod 3^j, backward word W, end form m = p + q t) needs q <= 4.5K*3^j,
// so every member z of its class has a T-preimage m in the slice with 2m <= 9K(2z-1)+... ; we use the
// weaker necessary condition  2m <= 1769481 z  (9K = 1769481), and NO path condition.
// Sieve: for every slice m <= M follow the T-orbit to 1 and mark each z on it with z <= Z, 2m <= 1769481 z.
// Any unmarked z <= Z (3 does not divide z), with 1769481 z <= 2M, lies in no certificate class.
// usage: ./witness E Z [print] [mult]   (mult: budget multiplier, 2 => m <= 9K z)
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int main(int c,char**v){
  int E=atoi(v[1]); u64 Z=atoll(v[2]); int pr=c>3?atoi(v[3]):20;
  u64 NK=1769481ULL*(c>4?atoll(v[4]):1); u64 M=(u64)(((u128)NK*Z)/2)+1;
  u64 mod=243ULL<<E, TR=0; for(u64 x=67;;x+=243) if((x+1)%(1ULL<<E)==0){TR=x;break;}
  std::vector<unsigned char> mark(Z+1,0); std::vector<unsigned int> cntz;
  u64 orbits=0, maxv=0;
  for(u64 m=TR;m<=M;m+=mod){ orbits++;
    u128 x=m; u128 lo=((u128)2*m+NK-1)/NK;       // z >= ceil(2m/NK)
    while(x!=1){ x=(x&1)?(3*x+1)/2:x/2; if(x<=Z && x>=lo){ if(mark[(u64)x]<255) mark[(u64)x]++; } if(x>maxv&& x<((u128)1<<64)) maxv=(u64)x; if(x>>100){fprintf(stderr,"overflow\n");return 1;} }
  }
  u64 n=0,w=0,first=0,nt=0,wt=0; u64 hist[6]={0,0,0,0,0,0};
  for(u64 z=4;z<=Z;z++){ if(z%3==0) continue; n++; int k=mark[z]; hist[k<5?k:5]++; if(z>Z/2){nt++; if(!k)wt++;} if(!k){ w++; if(!first)first=z; if((long long)w<=pr) printf("witness z=%llu\n",z);} }
  printf("NK=%llu ",NK); printf("E=%d A=%d slice m=%llu mod %llu, M=%llu orbits=%llu : z in [4,%llu], 3 !| z: %llu, with no slice preimage: %llu (%.6f), first %llu\n",E,E-2,TR,mod,M,orbits,Z,n,w,(double)w/n,first);
  printf("  top window (%llu,%llu]: %llu of %llu (%.3e)\n",Z/2,Z,wt,nt,(double)wt/nt);
  printf("  count histogram 0,1,2,3,4,>=5: %llu %llu %llu %llu %llu %llu\n",hist[0],hist[1],hist[2],hist[3],hist[4],hist[5]);
}
```

verify_witness.py (`python3 -I verify_witness.py E z [E z ...]`):

```python
# Independent exact check of witnesses: python3 -I verify_witness.py E z [E z ...]
# Claim: no m with m = 67 mod 243, m = -1 mod 2^E, 2m <= 1769481*z (i.e. m <= 4.5K z, K = 196609)
# has z on its shortcut orbit (T(n) = n/2 or (3n+1)/2).  Checks every such m by running its orbit to 1.
import sys
K = 196609
def check(E, z):
    assert z % 3 != 0 and z > 2
    mod = 243 * 2**E
    tr = next(x for x in range(67, 67 + mod, 243) if (x + 1) % 2**E == 0)
    n = 0; hits = []
    m = tr
    while 2*m <= 9*K*z:
        x = m; n += 1
        while x != 1:
            x = (3*x + 1)//2 if x & 1 else x//2
            if x == z: hits.append(m); break
        m += mod
    return tr, mod, n, hits
a = sys.argv[1:]
for i in range(0, len(a), 2):
    E, z = int(a[i]), int(a[i+1])
    tr, mod, n, hits = check(E, z)
    print("E=%d A=%d z=%d slice %d mod %d: %d members m <= 4.5K z checked, preimages of z among them: %d %s"
          % (E, E-2, z, tr, mod, n, len(hits), "WITNESS" if not hits else hits[:3]))
```
