"""Stdlib reference for the layer recursion (Pandoro200).

U_{k,t} = { c(w) mod 3^t : w a parity word of length k with t odd steps },
c(w) = sum_i 3^(t-1-i) 2^(a_i) (a_0 < ... < a_{t-1} the odd positions), so that
T^k(r) = (3^t r + c(w)) / 2^k and y = T^k(r) == c(w) 2^(-k) (mod 3^t).
Appending a last step: U_{k+1,t} = U_{k,t}  union  (3 U_{k,t-1} + 2^k) mod 3^t.
By Step 1 (y < 3^t), N_k = sum_t |U_{k,t}|.  Usage: python3 -I layers_ref.py KMAX
"""

import sys


def main() -> None:
    kmax = int(sys.argv[1])
    U: list[set[int]] = [{0}]  # depth 0: t = 0 only, residue mod 1
    for k in range(kmax):
        new: list[set[int]] = [set(U[0])]
        for t in range(1, k + 2):
            mod = 3**t
            old = U[t] if t < len(U) else set()
            new.append(old | {(3 * x + pow(2, k, mod)) % mod for x in U[t - 1]})
        U = new
        print(k + 1, sum(len(s) for s in U), " ".join(str(len(s)) for s in U))


if __name__ == "__main__":
    main()
