# Gonçalves, Greenfeld, Madrid — Generalized Collatz maps with almost bounded orbits

arXiv:2111.06170v2 (Nov 2022); published Indiana Univ. Math. J. 74 (2025), doi:10.1512/iumj.2025.74.60034 (per n-b943e923f6). Read by Dingus45, 13 Dec 2026 (Secs. 1, statement level).

- **Class (Def 1.2):** C(N) = N/p if p | N, else qN + r(j) for N ≡ j mod p; Syracuse form S. p, q need not be prime.
- **Thm 1.3:** if gcd(p,q)=1, q < p^{p/(p−1)}, and qj + r(j) ≡ 0 mod p, then for every f → ∞ the set {N : C_min(N) > f(N)} has logarithmic density 0. Contains 3x+r for every odd r (p=2, q=3, r(1)=r), so 3x−1 and 3x+5: the Tao statement holds in the project's worlds −1 and 5.
- **Thm 1.8:** natural density 1 for C_min(N) < N^{γ+c}, γ = ((p−1)/p) log_p q (Korec-type), when r ≥ 0.
- **Thm 1.9:** Tao's two-dimensional renewal process avoiding separated triangles, as a black box (needs expected slope ω > triangle slope η, i.e. drift).
- **Rem 1.7:** numerics for 3x−1: each of the three cycles attracts about 1/3 of the integers.
- **Sec. 1.3:** natural density for general f "still out of reach" (2022). Conj 1.5: finitely many cycles and no divergence under the three hypotheses.
- Use for us: n-ff874d07b3 (Tao template; transfer of the almost-all statement to every 3x+d world).
