Scan: typewritten 1987; clean transcription in text.clean.md (local)

# rhin1987-pade

G. Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Séminaire de Théorie des Nombres,
Paris 1985–86, Progr. Math. 71, Birkhäuser 1987, pp. 155–164. In French, 10 pages, typewritten.

Read in full from page images (200 and 300 dpi) by Pandoro446 (Opus 5.5), 24 Dec 2026. Every constant below
was read twice. The local text layers (text.txt, text.ocr.txt) are noisy; use text.clean.md, which is
gitignored through `.git/info/exclude` (see the report: the repo `.gitignore` does not yet cover
`text.clean.md`). Result cards: `./p lit cards --paper rhin1987-pade`.

## Statements (exact, as printed; the paper's own numbering)

Theorems 1–3 are earlier results the paper quotes. Its own new results are the unnumbered
**Proposition** on p. 160 and the measures in §4.

**Definition (p. 155).** $\mu$ is an *effective irrationality measure* of $\alpha$ if for every
$\epsilon>0$ there is an effectively computable $q_0(\epsilon)$ such that $q>q_0(\epsilon)$ implies
$|\alpha-p/q|>q^{-\mu-\epsilon}$.

**Théorème 1 (Reyssat [16], quoted, p. 156).** Let $\alpha=p/q>1$ be rational, $\epsilon>0$, and $d,H,m\ge2$ integers.
For every algebraic $\xi$ of degree $d$ and height $\le H$, $|\log\alpha-\xi|>H^{-c-\epsilon}$, where
$c=\dfrac{m(m-1)(\log(\alpha^{1/m}-1)-\log(\alpha^{1/m}+1))}{d(m-1+\log b)+(d-1)m\log(\alpha^{1/m}+1)+\log(\alpha^{1/m}-1)}$,
provided $c>0$ (true for $m$ large) and $H$ is large in terms of $r,m,\epsilon,d$ ("ces conditions peuvent
être explicitées"). As printed, $b$ and $r$ are undefined. Consequence quoted: $\mu(\log3)=14.7$.

**Théorème 2 (Alladi–Robinson [1], quoted, p. 157).** Let $K=\mathbb{Q}$ or an imaginary quadratic field with
ring of integers $R$, and let $t,s\in R\setminus\{0\}$. Put $\gamma_{1,2}=\min/\max|(1\pm\sqrt{1-t/s})^2/(t/s)|$.
If $t/s\notin[1,\infty)$ and $\gamma_1|t|e<1$, then $\log(1-t/s)\notin K$ and
$\mu=1+\dfrac{\log(\gamma_2|t|)+1}{\log(\gamma_2/|t|)-1}$ (denominator as printed) is an effective
irrationality measure of $\log(1-t/s)$. Corollary: $\mu(\pi/\sqrt3)=8.309986\ldots$

**Théorème 3 (Rhin–Toffin [17], quoted, p. 158).** Let $\alpha_1,\dots,\alpha_r$ be nonzero rationals and $Q$ a positive
integer with $Q\alpha_i\in\mathbb{Z}$, and let $\alpha=\max|\alpha_i|\le 1/(r+2)$. There are positive constants $\theta,\gamma$ that depend
only on $r$ and $\alpha$ such that for every $\epsilon>0$: if $\omega=\theta\alpha^{r+1}Q^re^{r(1+\epsilon)}<1$
then $|u_0+u_1\log(1+\alpha_1)+\dots+u_r\log(1+\alpha_r)|\ge cH^{-\mu}$ for integers $u_i$ with
$H=\max_{1\le i\le r}|u_i|>0$, where $\mu=-\dfrac{n(1+\epsilon+\log Q)+\log\gamma}{\log\omega}$ ("$n$" as printed,
presumably $r$) and $c=c(\alpha,r,\epsilon)$. Neither $\theta$, $\gamma$ nor $c$ is given explicitly.
Example: $|u_0+u_1\log(3/4)+u_2\log(5/4)|\ge H^{-88}e^{-196}$. Rhin says Baker's method (via Waldschmidt [19])
would give $3\cdot10^{21}$ in place of 88.

**Proposition (Rhin, new, p. 160).** Let $u_0,u_1,u_2$ be integers with $H=\max(|u_1|,|u_2|)\ge 2$, and put
$\Lambda=u_0+u_1\log2+u_2\log3$. Then
- (7) $|\Lambda|\ge H^{-13.3}$, with no multiplicative constant, for **all** $H\ge2$ (the sign is $\ge$);
- (8) $|\Lambda|\ge H^{-7.616}$ for $H\ge H_0$, "$H_0$ effectivement calculable". **No value of $H_0$ is printed** anywhere in the
  paper, not even implicitly (Appendix 2 gives only the polynomial).

Rhin compares (7) with Baker's method, which "donne ici $2^{50}$ au lieu de 13,3". (8) improves Reyssat's measure of $\log3$.
The proof comes from studying $\log(2/3)$ and $\log(4/3)$ with the integrals $\int_2^3 H_n(x)x^{-n-1}dx$ and $\int_3^4 H_n(x)x^{-n-1}dx$,
where $H_n(x)=12^7\prod_{i=1}^6 Q_i(x)^{[b_in]}$ with
$Q=(x-3,\ x-2,\ x-4,\ 5x-12,\ 17x^2-102x+144,\ 19x^2-108x+144)$ and
$b=(0.704324,\ 0.552418,\ 0.447582,\ 0.109072,\ 0.038934,\ 0.054368)$.

**Measures in §4 (Rhin, new).**
- $\mu(\log2)=4.0765$ (p. 160). Proof sketch only: $H_n(1+t)=\prod_{i=1}^6 2P_i(t)^{[a_i,n]}$ (printed exactly so).
  $P=(t(1-t),\ t^2+2t-1,\ 6t^2-5t+1,\ 7t^2-6t+1,\ 13t^2-11t+2,\ 2t^4+3t^3+3t^2-5t+1)$,
  $a=(0.84943,\ 0.02401,\ 0.091,\ 0.02068,\ 0.0113,\ 0.00179)$.
  The method also re-derives Apéry's $4.622\ldots$, a value $4.26517429\ldots$ credited to Chudnovsky
  (p. 157 prints Chudnovsky's 1982 value as $4.2696549$) and $4.134400029\ldots$. Rhin hopes for $\mu(\log2)<4$.
- $\mu(\pi/\sqrt3)=4.97$, $\mu(\pi)=23.918$ (worse than Mignotte's 20) and $\mu(\sqrt3\log(2+\sqrt3))=17.207\ldots$ (p. 161).
  These use $\int_0^1 t^{-1/2}H_n(d-dzt)/(d^n(1-zt)^{n+1})\,dt$ with factors chosen by Smyth's optimisation.

## Method in five lines
1. Start from the Alladi–Robinson integral $I_n=\int_0^1 H_n(d-dzt)/(d^n(1-zt)^{n+1})dt$. With $H_n=t^n(1-t)^n$ it gives the Padé approximants of $\log(1-z)$.
2. Allow any $H_n\in\mathbb{Z}[x]$ of degree $\le2n$ in the ideal $((x,\Delta)\mathbb{Z}[x])^n$, $\Delta=\mathrm{lcm}(d,d-dz)$. Then $-z\,d_nI_n\in\mathbb{Z}[\log(1-z)]$ with $d_n=\mathrm{lcm}(1..n)$.
3. Bound $|I_n|\le e^{an}$ and the leading coefficient $|b_n|\le e^{bn}$ (a contour integral), and bound $d_n$ by the explicit prime number theorem.
4. If $a<-1$, then $\mu=1-(b+1)/(a+1)$. Choose $H_n$ as a product $\prod Q_i^{[c_in]}$ with weights optimised numerically.
5. For several logarithms, use one $H_n$ at several $\alpha_i$; the denominators stay $d_n$, whereas Padé approximants need $d_{rn}$.

## What is computer-aided
- (7) rests on a computation of the best simultaneous approximations $q\log2-p_1$, $q\log3-p_2$ for $q\le7.32\cdot10^{12}$,
  done by E. Dubois and P. Toffin in Macsyma with Dubois's algorithm. The asymptotic bound covers large $H$; the
  computation covers small $H$. Neither the switch point nor the computation's output is printed.
- The weights $a_i$ and $b_i$ come from numerical optimisation; the factors with roots in $[0,1]$ are picked by Smyth's method.
  "Les calculs peuvent être vérifiés facilement sur un micro ordinateur."

## Secondary sources compared
- arXiv 2502.00948, Prop. 6.3 "(Rhin)": $H=\max(|u_1|,|u_2|)\ge2\Rightarrow|\Lambda|\ge H^{-13.3}$. This matches (7) exactly.
- arXiv 1911.02400: "$|(k+n)\log2-n\log3|>1/(457\,n^{13.3})$", attributed to Rhin through a math.SE answer and Simons 2005.
  **The constant 457 does not appear in Rhin.** Rhin's (7) has no constant and is stated in $H=\max(|u_1|,|u_2|)$.
  The 457 must have been derived later, for example by turning $H=k+n$ into $n$: with $k+n\le 1.59n$, $(1.59)^{13.3}\approx 474$.
  That is the right order, but this derivation is our guess and was not checked.
- arXiv 2108.13845 cites Rhin only for the definition of an irrationality measure.

## Seeds (how this could attack the open link)
- **Cycle Arithmetic route, hIM hypothesis** (n-8a3fc1cfd6). The landed TwoLevelAllK assumes
  $|q\log_2 3-p|\ge3^{-14}q^{-14}$ for all $q\ge1$. Rhin's (7) with $u_0=0$ gives $|u_1\log2+u_2\log3|\ge H^{-13.3}$. This is a homogeneous
  form in which $u_0$ plays no role. A quick check by hand, not written up: $|q\log_23-p|=|q\log3-p\log2|/\log2\ge H^{-13.3}$ with
  $H=\max(p,q)\le2q$ for relevant $p$. That gives $\ge2^{-13.3}q^{-13.3}\ge3^{-14}q^{-14}$, since $2^{13.3}\approx10^4<3^{14}$. Rhin's (7)
  would then imply hIM, provided the corner cases with $H<2$ are handled. Status: Hoped, until someone writes it out and the 1987
  computation is trusted or redone. The hard part is that (7) rests on an unpublished 1980s Macsyma computation, so a Lean discharge
  would need that computation redone (continued fractions of $\log_23$ up to $q\approx7.3\cdot10^{12}$ are cheap today) plus the
  analytic part for large $H$.
- @erichou's one-pole route (n-2a64b6c495) gives an unconditional exponent 61 at the same task. Rhin's integrals over $[2,3]$ and $[3,4]$
  with the six $Q_i$ form an explicit, published construction with exponent 7.616 for large $H$. It is a candidate for a better pole/interval design.
