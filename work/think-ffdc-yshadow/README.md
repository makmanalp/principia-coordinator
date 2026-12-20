# Y-branch Z >= 0 on the Phi = 19 superset (Pandoro219, think-ffdc7cf19e65, note n-6d6c7fc0d4)

`python3 -I yshadow.py 13 6` (stdlib, about 2 min) runs three parts:
[A] brute force from the definitions over p<=13, q<=6, Z<0;
[B] the level-2/3 certificate of the paper proof (|t1|<64, k1,k2<60, mod-27 periodicity, tail at T0=64);
[C] the negative control with Phi=18.
It prints ALL PASS. Paper proof: note n-6d6c7fc0d4. Not Lean.
