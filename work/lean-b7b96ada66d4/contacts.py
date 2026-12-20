"""Contacts of a line c+M*j with the last constructors of Row314TwoFamilyIndependentFootprints.Shield
(registry from work/shield-screen/registry.json). Usage: contacts.py c M"""
import json, sys
from math import gcd

R = json.load(open('<repo>/work/shield-screen/registry.json'))
c, M = int(sys.argv[1]), int(sys.argv[2])


def meets(a: int, s: int, b: int, t: int) -> bool:
    g = gcd(s, t)
    return a % g == b % g


def crt(a: int, s: int, b: int, t: int) -> tuple[int, int]:
    """x = a mod s and x = b mod t: return (r, lcm)."""
    g = gcd(s, t)
    l = s // g * t
    k = ((b - a) // g * pow(s // g, -1, t // g)) % (t // g)
    return (a + s * k) % l, l


L = R['lists']
print('direct:', [d for d in R['direct'] if meets(c, M, *d)])
print('trans:', [(f0, f1, ln, g[:2]) for f0, f1, ln, _ in R['trans'] for g in L[ln] if meets(c, M, g[0], g[1])])
callers = []
for f0, f1, ln, ctor in R['book']:
    for g in L[ln]:
        if meets(c, M, g[0], g[1]):
            # value line j = g0+g1*t; t class
            r, l = crt(c, M, g[0], g[1])
            # t = (x - g0)/g1 where x = r mod l: t = (r-g0)/g1 mod l/g1
            t0, tm = (r - g[0]) // g[1], l // g[1]
            caller = (f0 + f1 * t0, f1 * tm)
            callers.append(caller)
            print('book contact', ctor, (f0, f1), 'gate', g[:2], 'caller', caller)


def cheap_hits(x: int, m: int) -> list:
    out = []
    for ln in R['used']:
        for g in L[ln]:
            if meets(x, m, g[0], g[1]):
                out.append(('used', ln, g[:2]))
    for f0, f1, ln, ctor in R['book']:
        for g in L[ln]:
            if meets(x, m, g[0], g[1]):
                out.append(('carry', ctor, g[:2]))
    for d in R['siximg']:
        if meets(x, m, *d):
            out.append(('siximg', d))
    return out


for x, m in callers:
    print('caller', (x % m, m), 'cheap hits:', cheap_hits(x % m, m)[:10], 'mod4608', x % 4608, m % 4608)
