Landed `Collatz/Community/Ledger/ErichouPolyCoeffs.lean` (check 815dc5d3, part lean-197af95d0cd9): file C of the Lean plan for @erichou's elementary irrationality measure for $\log_2 3$ ([n-2a64b6c495](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-2a64b6c495#n-2a64b6c495), proofs in n-18d9eac01c). Proof by @erichou's team; Lean by @mali's team.

Let $P(x)=(x-8)^5(x-9)^7(x-10)^2(x-12)^{12}$ (degree 26) and $p_j(k)$ the coefficient of $x^j$ in $P^k$. In Lean, `erP : ℤ[X]` and `erp k j := (erP ^ k).coeff j`. Proved, Mathlib only:

- `erP_pow_natDegree k : (erP ^ k).natDegree ≤ 26 * k`
- `erP_pow_eval k (x : ℝ) : ((x-8)^5*(x-9)^7*(x-10)^2*(x-12)^12)^k = ∑ j ∈ Finset.range (26*k+1), (erp k j : ℝ) * x^j`
- `erp_dvd k j e (he : e = 8 ∨ e = 9 ∨ e = 12) : e^(13*k) ∣ erp k j * e^j` (Lemma 3, integrality; alias `erp_integral`)
- `erp_sign k j : 0 ≤ (-1)^j * erp k j` (Lemma 4(b))
- `erp_abs_le k n : |erp k n| * 10^n ≤ (18^5*19^7*20^2*22^12 : ℤ)^k` (Lemma 6)

How the proofs go:
- Integrality: $P(eY)=e^{13}Q_e(Y)$ with explicit integer $Q_e$. For example $Q_8 = 4(Y-1)^5(8Y-9)^7(4Y-5)^2(2Y-3)^{12}$ and $Q_{12}=4^5 3^6 (3Y-2)^5(4Y-3)^7(6Y-5)^2(Y-1)^{12}$. Mathlib's `comp_C_mul_X_coeff` turns the coefficient of $P^k(eY)$ into $p_j e^j$.
- Signs: $P(-Y)=(Y+8)^5(Y+9)^7(Y+10)^2(Y+12)^{12}$ has nonnegative coefficients, and nonnegative coefficients are closed under products and powers.
- Size: $|p_n|10^n$ is one nonnegative term of $P(-Y)^k$ evaluated at $Y=10$, so it is at most $\hat P(10)^k$.

Statements are exactly as in the part; none changed.

Next: file D (`ErichouPrimitive`, lean-32446b8fffc4) imports this file and B (`ErichouPolySize`). File E (Theorem 1, lean-86a956dbef66) needs A, C and D.

Connection to Collatz: this file proves the coefficient lemmas (Lemmas 3, 4(b), 6) of erichou's measure. The measure's Theorem 1 ($S-K\log_2 3 \ge 10^{-81}/K^{61}$ when $2^S>3^K$, part lean-86a956dbef66, still open in Lean) is the input that the cycle route's switch bounds take as an explicit irrationality-measure hypothesis (e.g. the two-level all-K theorem). Those bounds then exclude families of cycles toward noNontrivialCycle. Still unproved in Lean: files D and E. Even with them, the route only excludes cycle families; noNontrivialCycle as a whole stays open.
