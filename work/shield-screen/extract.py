"""Extract the Shield registries from the cached Lean text (import closure of PowerThreadClass,
PowerGate504Demand, Row314OwnerFloorDiscount). Text only; nothing is built or run from the Lean side.

Output: work/shield-screen/registry.json with
  comp      {ctor: listname}             Row314FootRank.CompanionBook
  lists     {qualified list name: [[c, s, clocks, backwards], ...]}   every `def X : List Gate/Receipt/Ticket`
  book      [[f0, f1, listname], ...]    Row314CarrySix.Book        (caller form, helper gates)
  trans     [[f0, f1, listname], ...]    Row314ConditionalInterior.Registered
  chosen    [listname, ...]              Row314WideSix.Chosen
  direct    [[c, s], ...]                Row314RepriceLower.DirectImages
  siximg    [[c, s], ...]                Row314TwoFamilyLower.SixImages (with the 946 mod 4608 side condition)
  used      [listname, ...]              Row314TwoFamilyIndependentOne.Used
"""
import json, re, sys, collections
paths = json.load(open('work/shield-screen/closure_paths.json'))
GATE = re.compile(r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩')
LISTDEF = re.compile(r'^(?:private )?def (\S+) : List (\S+) := \[(.*?)\]\s*$', re.M | re.S)
lists = {}; ltype = {}; conflicts = []
ind = collections.defaultdict(list)   # (namespace, inductive name) -> ctor lines
for path, lp in sorted(paths.items()):
    if not lp: continue
    txt = open(lp).read()
    ns = None
    m = re.search(r'^namespace (\S+)', txt, re.M)
    ns = m.group(1).replace('CollatzConjecture.', '') if m else '?'
    for m in LISTDEF.finditer(txt):
        name, ty, body = m.group(1), m.group(2), m.group(3)
        if ty.split('.')[-1] not in ('Gate', 'Receipt', 'Ticket'): continue
        gs = [[int(a), int(b), int(c), d == 'true'] for a, b, c, d in GATE.findall(body)]
        if ty.split('.')[-1] == 'Ticket' and not gs: continue      # a different Ticket structure
        q = ns + '.' + name
        if q in lists and lists[q] != gs: conflicts.append(q)
        lists[q] = gs; ltype[q] = ty
    cur = None
    for line in txt.split('\n'):
        m = re.match(r'^(?:private )?inductive (\S+)', line)
        if m: cur = (ns, m.group(1)); continue
        if cur and line.startswith('  | '): ind[cur].append(line[4:])
        elif cur and line.strip() and not line.startswith(' '): cur = None
def reg(ns, name): return ind[(ns, name)]
out = {'lists': lists, 'ltype': ltype}
def resolve(nm, opens):
    if nm in lists: return nm
    for o in opens:
        if o + '.' + nm in lists: return o + '.' + nm
    raise KeyError(nm)
comp = {}
for l in reg('Row314FootRank', 'CompanionBook'):
    m = re.match(r'(\S+) : CompanionBook (\S+)', l); comp[m.group(1)] = resolve(m.group(2), ['Row314FootRank'])
out['comp'] = comp
book = []
for l in reg('Row314CarrySix', 'Book'):
    m = re.match(r'(\S+) : Book ⟨(\d+),(\d+)⟩ (\S+)', l)
    book.append([int(m.group(2)), int(m.group(3)), resolve(m.group(4), ['Row314CarrySix']), m.group(1)])
out['book'] = book
trans = []
for l in reg('Row314ConditionalInterior', 'Registered'):
    m = re.match(r'(\S+) : Registered ⟨(\d+),(\d+)⟩ (\S+)', l)
    trans.append([int(m.group(2)), int(m.group(3)), resolve(m.group(4), ['Row314ConditionalInterior']), m.group(1)])
out['trans'] = trans
out['chosen'] = [resolve(re.match(r'(\S+) : Chosen (\S+)', l).group(2), ['Row314WideSix']) for l in reg('Row314WideSix', 'Chosen')]
out['direct'] = [[int(a), int(b)] for l in reg('Row314RepriceLower', 'DirectImages')
                 for a, b in re.findall(r'DirectImages \((\d+)\+(\d+)\*t\)', l)]
out['siximg'] = [[int(a), int(b)] for l in reg('Row314TwoFamilyLower', 'SixImages')
                 for a, b in re.findall(r'SixImages \((\d+)\+(\d+)\*t\)', l)]
used = []
for l in reg('Row314TwoFamilyIndependentOne', 'Used'):
    m = re.match(r'(\S+) : Used (\S+)', l)
    used.append(resolve(m.group(2), ['Row314TwoFamilyIndependentOne', 'Row314JointOwnOne', 'Row314IndependentOwnOne', 'Row314FootOne']))
out['used'] = used
json.dump(out, open('work/shield-screen/registry.json', 'w'))
print({k: len(v) for k, v in out.items()}, 'conflicts', conflicts[:5], len(conflicts))
print('raw ctor counts', {k: len(v) for k, v in ind.items() if k[1] in ('CompanionBook', 'Book', 'Registered', 'Chosen', 'DirectImages', 'SixImages', 'Used')})
