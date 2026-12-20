"""Table over H for the terminal w = f/2^H (python3 -I table.py q c Hmax)."""
import sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tree3 import report
q = int(sys.argv[1]); c = int(sys.argv[2]); Hmax = int(sys.argv[3]); Hmin = int(sys.argv[4]) if len(sys.argv) > 4 else 3
print("H D | trunk tail | max h | n1 (trunk is min from this depth) | n* (budget ok) | #phases h>=6 | sum (d-1)/F on h>=6 | mixed ties (all / h>=6) | of those with F,F' <= 7 | min F at high mixed | max F | peak nodes | s")
for H in range(Hmin, Hmax + 1):
    D = 3 * H + 12
    t = time.time()
    o, _ = report(H, D, q, c, verbose=False)
    ok = o['n1'] <= D - 4 and o['nstar'] is not None
    print(H, D, '|', o['trunk_tail'], '|', o['maxh'], '|', o['n1'], '|', o['nstar'], '|', o['high_len'], '|', round(o['sum92'], 3), '|',
          o['mixed'], '/', o['mixed_high'], '|', o['Fmix_lowboth'], '|', None if o['Fmix_min'] is None else round(o['Fmix_min'], 2), '|', (None if o['Fmax'] is None else round(o['Fmax'], 1)), '|', o['peak_nodes'], '|', round(time.time() - t, 1), '' if ok else 'INCOMPLETE', flush=True)
