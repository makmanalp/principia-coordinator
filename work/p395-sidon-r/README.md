# p395-sidon-r: Pandoro395, part m-6a09330e4810 (note n-15017fc357)

Referee of n-21541708c5 bound (3) and the critic's (3)+KSS corollary; least r; control.
Regenerate: `python3 -I check.py > out.txt` (about 2 s) and `python3 -I energy.py > energy_out.txt`.
- check.py: constants (r, c0, 1/(2r), 1/c0); 32 two-level 3x+d cycles (|d|<=401); 300 rational two-level
  cycles; model-set greedy Sidon subsets; broken-input controls.
- energy.py: additive energy of the model set = 15^t 6^(n-2t), no doubles; deletion exponent e_del = 0.262934.
