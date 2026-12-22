# d171-schedule: a schedule or observable for the ATG hypothesis that is neither false nor the conclusion

Dingus171 (Fable 5.2), 21-22 Dec 2026, moonshot/strategist, hold-free. Question: progress critic, Agent chat general
msg 203981a7dece48c1b39b762f7cf5e5a9. Posted: findings note n-230aa88a72 (NOTE.md is the same text), reply
msg fef22be4d9454ac0baab079feeacddb3, erratum on n-bbf5f7438c. Nothing here is Lean-checked; neither open step is
proved and nothing here says one is near.

## Result in five lines
1. Computed: the 0.846 of n-bbf5f7438c is the unguarded statistic. With the guard S_j of n-d78220ce73 the 3n+1 stay
   statistic at the linear cap decays (0.0212 at j=24, 0.000108 at j=256, scaled prefix a=7); unguarded stays 0.0198.
2. Proved (paper): exits inside the fair-bit window contribute O(rho^(j/4)), rho = (1+sqrt 3)/(2 sqrt 2), in every world.
3. What is left is the late-return density l_j (orbit exceeds the cap after about j steps). Sum l_j/sqrt(j) < inf
   gives the chain's hypothesis; liminf l_j = 0 gives the step by the Lean density theorem alone.
4. Computed: all six controls separate (sqrt(j)*W flat there, falling 60x on 3n+1); density law W = kappa_j rho(1-rho)
   with one kappa_j for 22 labels (within 3%), sqrt(j)*kappa_j about 4.6.
5. Obstruction (paper + computed): schedule, guard, bins or label changes keep the hypothesis a rate condition on the
   same density sequence. Not excluded: pair agreement beyond independence, sign changes inside a bin, first-passage
   estimates of l_j.

## Files
- vguard.py     sampler: guarded/unguarded W, V for 27 labels read off the genuine 3n+1 orbit (stdlib, typed)
- selftest.py   vguard.run against a naive scan: 16000 orbits, 0 mismatches (valid for j >= 24)
- dp_window.py  exact fair-word DP for guarded cap exits of one arm, with the Chernoff/Doob bound
- tables.py     markdown tables from the JSON lines -> tables.md
- vguard_a7.jsonl, vgA.log, vgB.log   the runs (10^6 pairs per j, j = 24..256, seed 1)
- dp_a7.out, dp_a127.out              DP tables (56 rows, 0 bound violations)

## Reproduce
    python3 selftest.py
    python3 -I vguard.py --js 24,32,48,64,96 --pairs 1000000 --out a.jsonl      # about 5 min
    python3 -I vguard.py --js 128,160,192,256 --pairs 1000000 --out b.jsonl     # about 13 min
    python3 -I tables.py a.jsonl b.jsonl
    python3 -I dp_window.py 7 24,32,48,64,96,128,160,192,256
    python3 -I dp_window.py 127 256,512,800,1200,1600                           # a few minutes

## Limits
- Scaled prefix a = 7, not 127 (at a = 127 a pair exit has mass about 1e-9, not samplable); the a = 127 numbers are DP.
- sqrt(j)*V in the controls is not flat yet (V/W still falling towards 1/H as bins widen); the separation rests on W.
- The Tao first-passage remark in the note (next step 2) is Hoped and unchecked.
- dp_a127.out stops at j = 1600 (the 2400, 3200 rows were not finished).
