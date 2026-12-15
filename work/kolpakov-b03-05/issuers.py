"""Coarse incidence grouped by ISSUER (primitive forms -> their node, Carry targets -> their CarrySix book, Direct ray):
exact sole-issuer density per issuer (measure.solerec).  Pandoro93.  Usage: python3 -I issuers.py TILE [--wide]"""
import sys, os, json
from fractions import Fraction
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from measure import union, solerec
from cats import meets, EDGES, IMG
name = sys.argv[1]
C = json.load(open(os.path.join(HERE, name + '.census.json'))); R, M = C['R'], C['M']
jc = lambda B0, B1: ((B0 - R) // M, B1 // M)
its = []
for o in C['occ']:
    g0, g1 = o['form']; w0, per = o['u']; its.append(jc(g0 + g1 * w0, g1 * per) + ('node%d' % o['node'],))
for nm, gi, f, g in EDGES:
    x = meets(g[0], g[1], R, M)
    if x: its.append(jc(g[0] + g[1] * x[0], g[1] * x[1]) + ('carry:' + nm,))
for i, f in IMG.items():
    x = meets(f[0], f[1], R, M)
    if x: its.append(jc(f[0] + f[1] * x[0], f[1] * x[1]) + ('direct:ray%d' % i,))
its = sorted(set(its))
sole = defaultdict(Fraction); multi = [Fraction(0)]
solerec(its, 0, 1, sole, multi)
U = union(its); assert sum(sole.values()) + multi[0] == U
deg = defaultdict(list)
for it in its: deg[it[2]].append(it)
print('%s by issuer: %d issuers ; union %.8f ; exactly one issuer %.8f ; >=2 issuers %.8f ; none %.8f' % (
    name, len(deg), float(U), float(sum(sole.values())), float(multi[0]), float(1 - U)))
top = sorted(sole.items(), key=lambda kv: -kv[1])
print('top 10 sole issuers (density in j):', ', '.join('%s %.3g' % (k, float(v)) for k, v in top[:10]))
print('top-10 share of the sole total: %.3f ; issuers needed for half of it: %d' % (
    float(sum(v for _, v in top[:10]) / sum(sole.values())),
    next(i + 1 for i in range(len(top)) if sum(v for _, v in top[:i + 1]) * 2 >= sum(sole.values()))))
x = 'node4575'
print('node4575: degree %s ; sole %s' % ('%.4g' % float(union(deg[x])) if x in deg else 0, '%.4g' % float(sole.get(x, 0))))
