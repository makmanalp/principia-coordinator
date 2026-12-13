#!/usr/bin/env python3
"""Assemble the deliverable tables from the tree.py outputs.  Dingus30, stdlib.
Usage: python3 -I assemble.py
Writes rd_24.tsv, rd_18.tsv, rd_16.tsv (ray, part, depth, stage, open count) and classes_all.tsv (ray, part, depth, residue,
modulus, status) with residue/modulus in the buyer-ray parameter t of each pilot (B = Bc + Bs t as in the note)."""
import os
PARTS = {  # k: list of (part label, [tree names, later ones override stages they contain], r0, m0)
    24: [('2-adic witnesses', ['k24_2adic', 'k24_2adic_h'], 0, 1), ('t=25 mod 27', ['k24_3adic', 'k24_3adic_h'], 25, 27)],
    18: [('t=17 mod 32', ['k18', 'k18_h'], 17, 32)],
    16: [('t=306 mod 4096', ['k16a'], 306, 4096), ('t=9778 mod 32768', ['k16b'], 9778, 32768)],
}
cl = open('classes_all.tsv', 'w'); cl.write('# ray\tpart\tdepth\tresidue\tmodulus\tstatus   (t = residue mod modulus; depth = binary digits of the tree parameter)\n')
for k, parts in PARTS.items():
    with open('rd_%d.tsv' % k, 'w') as fh:
        fh.write('# ray\tpart\tdepth\tstage\topen_count   (classes at this depth that may still hold a Source; stages cumulative: sieve, merge, helper)\n')
        for label, names, r0, m0 in parts:
            rows = {}
            for nm in names:
                if not os.path.exists(nm + '.rd.tsv'): continue
                for l in open(nm + '.rd.tsv'):
                    if l.startswith('#'): continue
                    d, stage, n = l.split('\t'); rows[(int(d), stage)] = int(n)
            for (d, stage), n in sorted(rows.items(), key=lambda z: (z[0][0], ['sieve', 'merge', 'helper'].index(z[0][1]))):
                fh.write('(2,%d)\t%s\t%d\t%s\t%d\n' % (k, label, d, stage, n))
            src = [nm for nm in names if os.path.exists(nm + '.classes.tsv')][-1]
            for l in open(src + '.classes.tsv'):
                if l.startswith('#'): continue
                w = l.split('\t'); d, r, m = int(w[1]), int(w[2]), int(w[3])
                cl.write('(2,%d)\t%s\t%d\t%d\t%d\t%s\n' % (k, label, d, r0 + m0 * r, m0 * m, w[4].strip()))
cl.close()
print(os.popen('wc -l rd_*.tsv classes_all.tsv').read())
