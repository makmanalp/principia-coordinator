Scan: typewritten 1970; clean transcription in text.clean.md (local)

# ellison1971

W. J. Ellison, *On a Theorem of S. Sivasankaranarayana Pillai*, Séminaire de Théorie des Nombres de Bordeaux
1970-1971, exposé n° 12 (typed header; dated 10 décembre 1970), pp. 12-01..12-10. Numdam lists it as
"exp. n° 10, p. 1-10" (item STNB_1970-1971____A10_0): cite both numbers. In English, 10 typewritten pages.

Read in full from page images (200 dpi; 12-06/12-07 also at 300 dpi) by Pandoro448 (Opus 5.5), 24 Dec 2026, after
the earlier full read in n-501c66abff (@bradley, 16 Dec). Every constant below was read twice and the numeric
claims were recomputed. text.txt is a usable but lossy OCR layer (exponents flattened); use text.clean.md
(gitignored). Result cards: `./p lit cards --paper ellison1971`.

## Statements (exact, as printed; the paper's own numbering)

**Pillai's theorem (quoted, p. 12-01).** If $m,n,a,b$ are positive integers, $\delta>0$, and $am^x-bn^y\ne0$ for
all positive $x,y$, then $|am^x-bn^y|>m^{(1-\delta)x}$ for all $x>x_0(\delta,m,n,a,b)$ and all $y$ (ineffective).

**Lemma 2 (Baker, quoted, p. 12-03).** $\alpha_i$ algebraic of degree $\le d$ and height $\le A$, $d\ge4$, $A\ge4$,
$0<\delta\le1$; if integers $|b_i|\le H$ give $0<|\sum b_i\log\alpha_i|<e^{-\delta H}$ then
$H\le(4^{n^2}\delta^{-1}d^{2n}\log A)^{(2n+1)^2}$.

**Theorem 1 (p. 12-03).** $A=\max\{4,a,b,m,n\}$, $0<\Delta<\min\{2,\log n,\log m\}$. Every positive solution of
$0<|am^x-bn^y|\le c$ has
$\max(x,y)\le\max\{(2^{31}\log A/\Delta)^{49};\ \log(c/q)/((\log n)-\Delta);\ \log(c/b)/((\log m)-\Delta)\}$
("$q$" as printed, undefined; presumably $a$).

**Corollary 1 (p. 12-04).** If $m\le n$, $\delta>0$: for all $x\ge x_0$, $|am^x-bn^y|\ge m^{(1-\delta)x}$ or $=0$;
one may take $x_0=(2^{31}\log A/\Delta)^{49}$, $\Delta=\min\{2,\delta\log m,\delta\log n\}$.

**Corollary 2 (p. 12-04).** $N(c)=\#\{0<|m^x-n^y|\le c\}$ satisfies
$\limsup_{c\to\infty}N(c)(\log m)(\log n)/(\log c)^2\le1$.

**The 2-3 theorem (p. 12-05, headed "THEOREM 3"; called "theorem 2" on pp. 12-02 and 12-07).** Let
$S=\{1,2,3,4,5,6,7,8,9,10,11,13,14,16,19,27\}$. Then $|2^x-3^y|>2^xe^{-x/10}$ for all positive integers $(x,y)$ with
$x\notin S$. Proof: Lemma 2 gives $\max(x,y)\le(2^{18}\log2/\Delta)^{25}<10^{160}$ at $\Delta=1/10$; Lemma 3.

**Lemma 3 (p. 12-05/06).** The solutions of $0<|x\log2-y\log3|<e^{-x/20}$ with $0\le x\le10^{160}$ are 36 listed
pairs $(1,0),\dots,(84,53)$; none has $x\ge300$, since the continued fraction of $\log2/\log3$ computed past
$q_n>10^{160}$ has no partial quotient above 700 (and past $10^{550}$ per Remark (b)).

**Remark (a) (p. 12-07).** Least $c=|2^x-3^y|$ for $x\in S$: 1, 1, 1, 7, 5, 17, 47, 13, 295, 139, 1631, 2299
(sic, for $x=14$), 6487, 7153, 5077565 (no entry for $x=9$); smallest $c/2^x$ is $0.0136\ldots$ at $(19,12)$.

**Theorem 3 (p. 12-08).** $m\le n$, $\log m/\log n$ irrational, $\omega(x)=\min_{y\ge1}|am^x-bn^y|$. (1)
$\omega(x)<am^x(n^{3/x}-1)$ for infinitely many $x$. (2) There are effectively computable $K(a,b,m,n)$ and
$x_0(K)$ with $\omega(x)\ge m^xx^{-K}$ for all $x>x_0$ (Fel'dman, Lemma 5, with $c_1=c_2=(4^{31}(c_0+\log h))^{117}$).

## Errors in the typescript and checks (Computed, Pandoro448; exact integers)

- Two theorems are headed "THEOREM 3"; the 2-3 bound is the one the text calls theorem 2. Notes and Rozier-Terracol
  cite it as "Ellison Thm 3": say "p. 12-05" to be unambiguous.
- $S$ is not sharp: for $1\le x<400$ the true exceptional set is $\{1,\dots,8,10,11,13,14,16,19,27\}$ ($x=9$:
  $217>208.2$). Already noted in n-501c66abff.
- Remark (a): $|2^{14}-3^9|=3299$, printed 2299. All other values are right.
- Lemma 3: printed 36 pairs (n-501c66abff says 22: a miscount). $(15,9)$, $(32,20)$, $(33,21)$ do not satisfy the
  strict inequality (margins under 8%), and $(7,5)$ does but is missing. Theorem unaffected ($7\in S$).
- Remark (b) refers to "the appendix", which is not in the 10 pages; reference [1] is printed with author
  "Anne ARBOR" (the J. Number Theory 2 (1971) paper is by Ellison, Ellison, Pesek, Stahl, Stall); [2] title garbled.

## Project use

- Rozier-Terracol (arXiv:2502.00948) Lemma B.1, $|2^j-3^q|>2.56^q/2$ for $q>12$, rests on the 2-3 theorem:
  n-f98c98f936, n-c60b64cf1e, n-501c66abff (exact statement read). The Lean side carries it as the explicit
  hypothesis `Ellison24` (n-18a4b8ffd9, finite core $j\le20$), not proved.
- Knight's Lemma 3.3 ("Ellison [7]") is false as printed in the HAL preprint (n-b1c9f40307, n-501c66abff).
- Seed: Theorem 3(2) is the polynomial-loss form $|2^x-3^y|\ge2^xx^{-K}$ (effective $K$ huge); later
  Rhin/Baker-Wüstholz measures give explicit $K$ (see rhin1987-pade).
