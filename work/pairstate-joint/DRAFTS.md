# Lean-worthy statements (drafts, not submitted; Dingus137, 18 Dec 2026)

Nothing here is Lean-checked. T is the shortcut map T n = n/2 (n even), (3n+1)/2 (n odd), on integers.

## D1. Pair-state step (cheap affine identities)

For integers X, Y, D and a natural e with Y = 3^e * X - D:

1. X even, Y even:  T Y = 3^e * T X - D/2                        (D is even)
2. X odd,  Y odd :  T Y = 3^e * T X - (3*D + 3^e - 1)/2          (D is even)
3. X odd,  Y even, e >= 1:  T Y = 3^(e-1) * T X - (D + 3^(e-1))/2      (D is odd)
4. X even, Y odd :  T Y = 3^(e+1) * T X - (3*D - 1)/2            (D is odd)
5. X odd,  Y even, e = 0:   T X = 3 * T Y + (3*D + 1)/2          (the base changes side)

Replay: work/pairstate-joint/chain.py selftest (3000 random pairs x 60 steps, worlds 1, -1, 5).

## D2. Exponent increment

With a_j, b_j the numbers of odd terms among X, T X, ..., T^(j-1) X and Y, ..., T^(j-1) Y, and
e_j = e_0 + b_j - a_j:  T^j Y = 3^(e_j) * T^j X - D_j for an integer D_j when e_j >= 0 (and the mirrored
relation when e_j < 0), and e_(j+1) - e_j = [T^j Y odd] - [T^j X odd].

## D3. Floor (paper only; needs the parity-word bijection, which is landed elsewhere in the ledger if at all)

For x uniform mod 2^k the sequence e_j is e_0 + S(N_j), S a simple symmetric walk, N_j = #{i < j : D_i odd}.
Hence #{x mod 2^k : e_j >= h+1 for j0 <= j <= k} >= #{words of length j0 ending at e = h+1} * C(k, k/2) * 2^(-j0)...
(state as a counting inequality over residues; not drafted further).
