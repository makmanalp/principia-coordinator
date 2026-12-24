# p386-unit-flux: unit-class Hart §5 cancellation for T_d (think-50db878211b8)

Pandoro386, 24 Dec. Paper proof in the posted note (draft: note.md). Stdlib scripts, all exact or fixed-bound:

- `python3 -I unit_flux.py 4500000 > out_unit_flux.txt` (about 3 min): C1 unit preservation, C2 invariance of the
  zero-extended label, C3 flux differences, C4 mod-3 equidistribution among units, C5 exact split (Fractions),
  C6/C6b negative controls. Worlds d = 1, 5, 23 (QR label), 29, 1091 (basin of 77213).
- `python3 -I transfer_d.py > out_transfer_d.txt` (about 90 s): C7 dilation identity L^d f = L^1 f_d (gcd(q,d)=1),
  C8 no decay at q | d.
- `python3 -I mutate_c7.py > out_mutate_c7.txt`: negative control for C7 (drop the dilation).
