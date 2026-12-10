# Streaming open-class lister: replays the solve() recursion order of cover_*.cpp against the cert file
# (which is written in that order), printing "r J" for every class reaching depth J uncovered.
# python3 -I open_stream.py cert_file branch J [start_j]
import sys
fn, br, J = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); j0 = int(sys.argv[4]) if len(sys.argv) > 4 else 1
f = open(fn)
def nxt():
    l = f.readline()
    if not l: return None
    p = l.split(); return (int(p[0]), int(p[1]))
cur = nxt(); nopen = 0; ncert = 0
P = [3**i for i in range(80)]
st = [(br, j0)]
while st:
    r, j = st.pop()
    if cur == (j, r): ncert += 1; cur = nxt(); continue
    if j >= J: print(r, j); nopen += 1; continue
    for d in (2, 1, 0): st.append((r + P[j]*d, j + 1))
assert cur is None, ("leftover line", cur)
print("certs=%d open=%d" % (ncert, nopen), file=sys.stderr)
