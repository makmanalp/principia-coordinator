# A clock estimate from Tao's positive majorant

[Stopped comparison](linear-anchors.md) · [Cap profile](cap-profile.md) · [Handoff](handoffs/tao-clock.json)

This short derivation uses [Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Lemma 7.2 and Proposition 7.3, equation (7.10), pp. 34–35](https://arxiv.org/pdf/1909.03562#page=34). It removes the December manuscript assumption from the renewal argument. It also allows any fixed multiple of logarithmically many prescribed odd steps. The much longer **linear** prescription in [the main comparison](linear-anchors.md#1-precise-transfer) still uses the stronger estimate cited there.

## 1. Estimate

Let $G_i$ be independent with $\Pr(G_i=j)=2^{-j}$ for integers $j\ge1$. Write

$$
 P_j=\sum_{i\le j}G_i,\qquad
 V_j=\sum_{i\le j}3^{i-1}2^{-P_i}.
$$

Set $E_{n,n+h}$ equal to the total variation distance between the law of $(V_n\bmod 3^{n+h},P_n)$ and the law with the upper $h$ trits replaced by fresh uniform trits, the lower $n$ trits and clock unchanged. For fixed $C,A>0$,

$$
 \boxed{\qquad E_{n,n+h}\ll_{C,A} n^{-A}
       \quad (0\le h\le C\log_2(2n)).\qquad} \tag{1}
$$

The clock is retained in the joint law. This estimate does not divide by the probability of a clock.

## 2. Character estimate with a clock

First take $r$ independent gaps. For $r\le m\le r+C'\log_2(2r)$ and a primitive character $\chi$ modulo $3^m$, we claim

$$
 \sum_{p\ge r}\left|\mathbb E\left[\chi(V_r)\mathbf1_{P_r=p}\right]\right|
 \ll_{C',A}r^{-A}. \tag{2}
$$

Pair consecutive gaps. Reveal each pair sum $b_j=G_{2j-1}+G_{2j}$ and also the unpaired last gap when present. Their values determine the clock. The split of any pair, given its sum, is independent of the splits of the other pairs. With $s_j=b_1+\cdots+b_j$, the pair contributes

$$
 3^{2j-2}2^{-s_j}(2^{G_{2j}}+3)
$$

to $V_r$. Consequently the modulus of the conditional expectation is bounded by the product of the pair moduli. Summing the left side of (2) over clocks costs no factor here. Given the revealed data only one clock occurs, and the triangle inequality can be used within each clock.

Use Tao's white points for the modulus $3^m$ and character $\chi$. For a pair with $b_j=3$ the possible factors in parentheses are 5 and 7 with equal probability. By Lemma 7.2 the modulus of their character average is at most $\exp(-\epsilon^3)$ when $(j,s_j)$ is white. Every other pair has modulus at most one. This is exactly the positive majorant in (7.10), except that it runs through $\lfloor r/2\rfloor$ pairs. Append independent gaps up to $m$ **only for comparison of the majorants**. Their extra factors cost at most

$$
 \exp\!\left(\epsilon^3(\lfloor m/2\rfloor-\lfloor r/2\rfloor)\right),
$$

a fixed power of $r$. The original pair colors are unchanged. Apply (7.10) with an increased exponent to obtain (2). The use of the positive majorant matters here. A bound for the unconditioned character average by itself would not imply (2).

## 3. Summing over the trit frequencies

Take $l=\lfloor 9n/10\rfloor$, $r=n-l$, $q=n+h$, $M=3^q$. For the first $l$ gaps discard the clocks $p<\lceil17n/10\rceil$ and $p>4n$. Their probability is exponentially small by the moment generating function of a gap, since the mean clock is $2l$. For a retained $p$ set

$$
 F_p(\xi)=\mathbb E[\exp(2\pi i\xi V_l/M)\mathbf1_{P_l=p}],
 \qquad 0\le\xi<M,
$$

using modular division in the exponent. We have the elementary collision bound

$$
 \sum_{p\ {\rm retained}}\sum_{\xi\bmod M}|F_p(\xi)|^2
 \le 2\mathbb E[(M 2^{-P_l}+V_l)
                        \mathbf1_{P_l\ {\rm retained}}]=O_C(n). \tag{3}
$$

Indeed at a given clock $p$ the integer numerator $W=2^p V_l$ determines the word. Its 2-adic valuation is $p-P_l=0$, and the final term equals $3^{l-1}$. Remove that term. The valuation of the remainder gives $p-P_{l-1}$ since only the last remaining term has that smallest exponent of two. Continue to recover every $P_i$. For one word, at most $1+W/M$ words at the same clock have smaller or equal positive numerator congruent to $W$ modulo $M$. Each has unconditional weight $2^{-p}$. Count both orders and use character orthogonality to obtain (3). The first integrand term is bounded because $(\log_2 3)q<1.7n$ eventually. The mean of $V_l$ is $l/3$ since $\mathbb E2^{-G_i}=1/3$.

Keep the two clocks separately. At frequency $\xi$ the Fourier coefficient for a fixed first clock $p$ and second clock $p'$ factors as

$$
 F_p(\xi)\ \mathbb E\big[\chi_\xi(3^l2^{-p}V'_r)
                       \mathbf1_{P'_r=p'}\big],
 \qquad\chi_\xi(z)=\exp(2\pi i\xi z/M),
$$

by independence of the two words, with primes denoting the second word. Resampling kills exactly the characters with conductor $3^d$ for $n<d\le q$ and preserves the others. For each killed character the second factor uses a primitive character of conductor $3^{d-l}$ with $r<d-l\le r+h$. By (2) it is $O_{C,B}(n^{-B})$ uniformly for every fixed $B$. Multiplication by $2^{-p}$ is invertible and does not change the conductor.

Discard also second clocks above $4n$, of exponentially small mass. For each retained pair of clocks, the sum of the absolute differences over residues is at most the square root of the sum of squared Fourier differences by Cauchy–Schwarz and Plancherel, with the unnormalized transform above. This is $O_{C,B}(n^{1/2-B})$ by (3). Sum over $O(n^2)$ clock pairs, choose $B>A+3$, restore discarded mass and forget the separate clocks in favor of their sum. This proves (1). No dependence on the number of trit residues remains.

## 4. Consequences for the original matrix

In [equation (2) of the stopped comparison](linear-anchors.md#1-precise-transfer) take $n=\lfloor k/10\rfloor$, $h=\lceil C\log_2 k\rceil$, $m=\lfloor k/4\rfloor$, $b=d=\lfloor k/8\rfloor$. The two geometric clock tails and $2^{-b}$ decay exponentially. Equation (1) therefore gives $O_A(k^{-A})$ overall for every fixed $A$. The family of smaller reference inputs $2^h A'-1$ has fewer than $2X/k^C$ members, counting duplicates, for $X=2^k$. Equation (5) there has the same accuracy at a linear cap for the cycle label if $C$ is chosen sufficiently large in terms of $A$, since a tail exponential in $h$ is now polynomial in $k$. The additional $O(X/L)$ remains for the stay label.

In particular (1) at $h=1$ suffices for [the repeated comparison](linear-anchors.md#6-repetition-and-a-cap-of-3x-for-the-relative-error-test) and the [linear-cap profile](cap-profile.md). Neither use requires the stronger linear range for $h$. The missing upper bound on the failed reference mass remains open.
