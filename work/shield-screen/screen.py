"""The exact height-one Shield as a union of progressions, from the landed definitions (text only).

Shield  = Row314CarrySixShield.Shield CheapSix          (Row314TwoFamilyIndependentFootprints.Shield)
        = Transition-closure of S0,
S0      = {c : RShield c and (DirectImages c or exists b, CheapSix b and Edge b c)}
RShield = Transition-closure of Seed = LegacyH1 u Needed u DirectImages      (Row314RebookedFootprints)
CheapSix b = SixDonor b or (b%4608=946 and exists a, Edge a b) or SixImages b
"""
import json, sys, time
sys.path.insert(0, 'work/shield-screen')
from apset import *
R = json.load(open('work/shield-screen/registry.json'))
L = R['lists']
def gates(name): return [(g[0], g[1]) for g in L[name]]
H1 = (82, 576)
t0 = time.time()
def log(*a): print('[%6.1fs]' % (time.time() - t0), *a, flush=True)

# ---------- Foot and the seeds ----------
foot = APSet(); legacy = APSet()
b81_28_seeds = [g[0] for g in L[R['comp']['of81_28']]]
for ctor, name in R['comp'].items():
    is28 = [g[0] for g in L[name]] == b81_28_seeds
    for c, s in gates(name):
        foot.add((c % s, s))
        if not is28:
            x = crt_pair(c % s, s, 82, 576)
            if x: legacy.add(x)
log('Foot gates', foot.n, 'LegacyH1 classes', legacy.n)
direct = [(c, s) for c, s in R['direct']]
needed = APSet()
for name in R['chosen']:
    for c, s in gates(name):
        x = crt_pair(c, s, 82, 576)
        if x is None: continue
        # Needed also asks Foot b: keep the part inside Foot
        if foot.covered(x): needed.add(x)
        else:
            for fa in list(foot.items()):
                y = crt_pair(x[0], x[1], fa[0], fa[1])
                if y: needed.add(y)
log('Needed classes', needed.n, 'DirectImages rays', len(direct), 'direct mod 576:', sorted(set(c % 576 for c, s in direct)))

trans = [(f0, f1, [(c, s) for c, s in gates(nm) if crt_pair(c, s, 82, 576)]) for f0, f1, nm, _ in R['trans']]
for f0, f1, gs in trans:
    for c, s in gs: assert s % 576 == 0 and c % 576 == 82, (c, s)

def closure(seed, label):
    """least set containing seed and closed under Transition; returns APSet and per-round counts."""
    S = APSet()
    frontier = []
    for ap in seed:
        if S.add(ap): frontier.append(ap)
    rounds = []
    depth = 0
    while frontier:
        depth += 1
        new = []
        for f0, f1, gs in trans:
            tcs = APSet()
            for ap in frontier:
                tc = preimage(f0, f1, ap)
                if tc: tcs.add(tc)
            for tc in tcs.items():
                for g0, g1 in gs:
                    im = image(g0, g1, tc)
                    if S.add(im): new.append(im)
        rounds.append(len(new))
        log(label, 'round', depth, 'new progressions', len(new), 'total', S.n)
        frontier = new
        if depth > 60: raise SystemExit('closure did not stabilise in 60 rounds')
    return S, rounds

if __name__ == '__main__':
    seed = list(legacy.items()) + list(needed.items()) + direct
    RS, rr = closure(seed, 'RShield')
    json.dump({'rounds': rr, 'aps': sorted(RS.items())}, open('work/shield-screen/out_rshield.json', 'w'))

    # ---------- CheapSix ----------
    SIX = (946, 4608)
    cheap = APSet(); src = {'SixDonor': 0, 'EdgeTarget': 0, 'SixImages': 0}
    for name in R['used']:
        for c, s in gates(name):
            x = crt_pair(c, s, *SIX)
            if x and cheap.add(x): src['SixDonor'] += 1
    for f0, f1, name, _ in R['book']:
        for c, s in gates(name):
            x = crt_pair(c, s, *SIX)
            if x and cheap.add(x): src['EdgeTarget'] += 1
    for c, s in R['siximg']:
        x = crt_pair(c, s, *SIX)
        if x and cheap.add(x): src['SixImages'] += 1
    cheap = cheap.prune()
    log('CheapSix progressions', cheap.n, src, 'measure inside 946 mod 4608:', float(measure(list(cheap.items())) * 4608))
    # caller forms: all 946 mod 4608?
    log('Book caller forms mod 4608:', sorted(set((f0 % 4608, f1 % 4608) for f0, f1, _, _ in R['book'])))
    json.dump(sorted(cheap.items()), open('work/shield-screen/out_cheapsix.json', 'w'))
