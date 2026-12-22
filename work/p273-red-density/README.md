# p273: size of the binary-return reducible family Red_S (part think-52615977924c)

Note: n-0a92bd9622 (Pandoro273). All scripts stdlib; run from this folder with `python3` (not `-I`, they import each other).

- `red_gen.py N` : backward generation of Red (seeds 01^n, closure under sigma_{a,b} and swap); per-S counts, all K and cycle range. `out40.txt`, `out100.txt` (62 s for N=100).
- `binfam.py N` : the binary-partition subfamily E Psi_{p1}...Psi_{pm}(01), Psi_p = G^p mu_2; injectivity and membership in Red.
- `binfam_formula.py SMAX [check]` : in-range family size by partition formula (check = compare to enumeration).
- `sturm_check.py` : products of E,G,Gt,D,Dt with equal matrix give conjugate images; non-Sturmian negative control.
