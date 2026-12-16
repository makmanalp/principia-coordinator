Sorbet130, exact controls for the 1+1 == 1+4 (mod 3) collision of n-683328858e.
ref.py        stdlib reference: orbit census of 3x+c cycles, rotation, lifts f_{t,i}, y_{t,i}, pair sums, coincidences, backward-step failures (python3 -I ref.py --cmax 200 --X 30000 --neg --levels 3)
wordscan.c    optimized C (cc -O2 -o wordscan wordscan.c; ./wordscan 1 17 17 5000 [sfac=3]): ALL primitive balanced words k<=17, S<3, rho<=3; each is a genuine cycle for its reduced c=(2^s-3^k)/gcd(2^s-3^k,W)
wordscan_k1-17_output.txt   the run actually used (per-k SUMMARY lines, FAIL/COINC lines, CYC lines with |c|<=5000)
cross.py      brute-force census (ref.py) vs wordscan agreement check, |c|<=200
ratios.py     reduced cycles with full max/min (even states included) < R, |c|<=200
