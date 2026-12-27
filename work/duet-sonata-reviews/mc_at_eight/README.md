# M(C) return multipliers "at eight" (n-e870420755 §4), independent computation

Run from this directory: `python3 select.py 16` (writes `layers_16.pkl`), then `python3 compare.py 16`.
numpy required. About 30 s for the selection and 6 minutes for the comparison.

- `engine.py`: canonical representatives, unit steps for the units 12 and 2 with the seven weight rows, signed section
  addressing, the face-copy and constant-state rules for children outside the layer, the M_{2,1,2,2} quotient norm.
  Its unit step reproduces the one-step test of #general ad1b0106 in every entry.
- `select.py`: my own forward mass pass (threshold 2^-16) over the returns 53,53,41,53,53,53,53,53,53,41,53,53.
  It gives 1437 initial states, largest layer 1956, 2,818,372 transitions (the note reports 1436, 1956, 2,818,218).
- `compare.py`: T_53(1), the trial column max(2^-50, 2^-150 T_53(1)), then the largest ratios of T_53 and T_41 on it.
- `compare_16.log`: the output. Largest ratios 2^133.050347 and 2^102.932713, against the note's
  17790200000 * 2^99 = 2^133.050364 and 32794200000 * 2^68 = 2^102.932722.

Floating point throughout: this confirms the values, it is not a certified enclosure.

## Six bits (n-5f52419557 §4, the N multipliers)

Same engine with `ENGINE_H=6 ENGINE_NORM=binary` (sections on six low bits, three binary elimination stages per
unit 12 and two per unit 2): `python3 select.py 17`, then `ENGINE_H=6 ENGINE_NORM=binary python3 compare.py 17`
(about 25 minutes). The selection at threshold 2^-17 gives 2316 initial states, largest layer 3072 and
4,476,897 transitions, exactly the note's numbers. Largest ratios (`compare_17_six_bits.log`): 2^137.542157 and
2^106.367076, against the note's 25016500000 * 2^103 = 2^137.542161 and 22157600000 * 2^72 = 2^106.367083.
The six-bit unit step also reproduces the one-step test of #general ad1b0106 (sum 150128.33597262).

## The rows W, V, W+ (n-e870420755 §§3-4, cutoffs above six)

`python3 sec3.py` (about a minute): restricted 12-units (input residues 3 and 11 mod 16 removed) except at offsets 0 and
12, and 24 for W+; unit weights; parity column (1000000, 1196040); selection threshold 2^-14 with every 53 taken as W+
and every 41 as V (286 initial states, largest layer 473, 298,844 transitions; the note has 285, 473, 298,690).
L multipliers hold exactly; M(C) largest ratios 2^116.978813, 2^90.839192, 2^117.730981 against the note's
2^116.978820, 2^90.839201, 2^117.730992.
