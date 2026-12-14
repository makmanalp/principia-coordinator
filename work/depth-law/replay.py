"""Replay against landed Lean TEXT (read only, nothing built):
 PowerDepth14Paths.rays (6 rows), PowerDepth13Shield (12 rows), PowerDepth12Protocol.narrow (21) and .wide (2)."""
import re, json, subprocess, sys
def lean(stem):
    p = subprocess.run(['./p', 'lean', 'get', stem], capture_output=True, text=True).stdout.strip().split('\n')[-1]
    return open(p).read()
def pairs_after(txt, name):
    i = txt.index(name); j = txt.index('[', i); k = txt.index(']', j)
    return [(int(a), int(b)) for a, b in re.findall(r'\((\d+),\s*(\d+)\)', txt[j:k])]
law = json.load(open('work/depth-law/out_law.json'))
tab = {r['k']: r for r in law['table']}
ok = True
# depth 14: rows in t
t14 = pairs_after(lean('PowerDepth14'), 'def rays : List')
mine = sorted(tuple(x) for x in json.load(open('work/depth-law/out_depth14.json'))['rows'])
print('depth 14:', len(t14), 'Lean rows;', 'MATCH' if sorted(t14) == mine else 'DIFFER'); ok &= sorted(t14) == mine
# depth 12 odd half: physical progressions
txt = lean('PowerDepth12Protocol')
nar = pairs_after(txt, 'def narrow : List'); wid = pairs_after(txt, 'def wide : List')
m_n = sorted(tuple(x) for x in tab[12]['narrow']); m_w = sorted((p[0], p[1]) for p in tab[12]['wide_list'])
print('depth 12 narrow:', len(nar), 'Lean rows;', 'MATCH' if sorted(nar) == m_n else 'DIFFER'); ok &= sorted(nar) == m_n
print('depth 12 wide:', len(wid), 'Lean gates;', 'MATCH' if sorted(wid) == m_w else 'DIFFER', m_w); ok &= sorted(wid) == m_w
# depth 13: any list of 12 (t0, stride) pairs in PowerDepth13Shield
txt = lean('PowerDepth13Shield')
m13 = sorted(tuple(x) for x in json.load(open('work/depth-law/out_depth13.json'))['rows'])
found = None
for mm in re.finditer(r'def (\w+) : List \(ℕ × ℕ\) :=', txt):
    L = pairs_after(txt[mm.start():], mm.group(1))
    print('   PowerDepth13Shield.%s: %d pairs' % (mm.group(1), len(L)))
    if sorted(L) == m13: found = mm.group(1)
print('depth 13:', 'MATCH with ' + found if found else 'no literal list equal to mine (see below)')
if not found:
    # try as physical progressions b = 82 + 2359296 t
    phys = sorted((82 + 2359296 * t, 2359296 * s) for t, s in m13)
    for mm in re.finditer(r'def (\w+) : List \(ℕ × ℕ\) :=', txt):
        L = pairs_after(txt[mm.start():], mm.group(1))
        if sorted(L) == phys: print('depth 13: MATCH (physical) with', mm.group(1)); found = 1
print('ALL PASS' if ok and found else 'CHECK')
