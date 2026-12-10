# List the classes r mod 3^J (J = jmax of the run, default 30) that a certificate file leaves uncovered.
# python3 -I open_classes.py cert_file branch [J]   -> prints "r j" per open class; branch = 1 or 2 (z mod 3)
import sys
sys.setrecursionlimit(10000)
fn, br = sys.argv[1], int(sys.argv[2]); J = int(sys.argv[3]) if len(sys.argv) > 3 else 30
seen = set()
for line in open(fn):
    p = line.split()
    if len(p) == 4: seen.add((int(p[0]), int(p[1])))
out = []
st = [(br, 1)]
while st:
    r, j = st.pop()
    if (j, r) in seen: continue
    if j == J: out.append(r); continue
    for d in range(3): st.append((r + 3**j*d, j + 1))
for r in sorted(out): print(r, J)
print("open classes at depth %d: %d" % (J, len(out)), file=sys.stderr)
