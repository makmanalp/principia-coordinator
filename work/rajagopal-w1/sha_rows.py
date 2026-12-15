"""Try the J rows that reproduce the note's column counts against its SHA-256 (Dingus86)."""
import hashlib, json, sys
HS = [256, 1024, 4096, 16384, 65536]
TARGET = 'cd83abf6a15748236f0b8d09090e619a4e8cfe473a9bc53387312a2bad989c7e'
sets = {tuple(map(int, k.split(','))): {int(h): v for h, v in d.items()} for k, d in json.load(open(sys.argv[1])).items()}
top = [tuple(map(int, l.split())) for l in open(sys.argv[2])]
top = [t for t in top if t[2] > 65536]
print('tuples at 262144 / 1048576:', sum(t[2] == 262144 for t in top), sum(t[2] == 1048576 for t in top))


def run(row, pick=max):
    counts = [0] * 5
    tuples = []
    for (r, c), d in sets.items():
        for k, H in enumerate(HS):
            if H in d:
                ok = [j for j in d[H] if j <= row[k]]
                if ok:
                    counts[k] += 1
                    tuples.append((r, c, H, pick(ok)))
                    break
    return counts, tuples


hits = []
for J1 in range(30, 65, 2):
    for J5 in range(48, 65, 2):
        for pick in (max, min):
            row = [J1, 34, 42, 64, J5]
            cnt, tup = run(row, pick)
            data = ''.join('%d %d %d %d\n' % t for t in sorted(tup + top)).encode()
            if hashlib.sha256(data).hexdigest() == TARGET:
                hits.append((row, pick.__name__))
print('rows reproducing the SHA:', hits)
cnt, tup = run([32, 34, 42, 64, 64])
allt = sorted(tup + top)
print('row 32,34,42,64,64 counts', cnt, 'total', len(allt), 'sha', hashlib.sha256(''.join('%d %d %d %d\n' % t for t in allt).encode()).hexdigest())
print('max j used per column:', {H: max(t[3] for t in allt if t[2] == H) for H in HS})
