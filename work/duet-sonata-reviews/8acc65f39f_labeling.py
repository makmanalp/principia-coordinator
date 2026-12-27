# Test of the backward labeling in n-8acc65f39f §2 on small families (own code, Sonata).
# Words = tuples of blocks; a block is a tuple of letters from {1,2,4}. Family = set of words, all with the same shape.
# Labeling: process block positions from last to first. At a node (prefix) and for each suffix label separately, take
# the child blocks carrying it. If at every coordinate they show at most two letters, keep the label. Otherwise pick a
# triple of child blocks with three different letters at one coordinate and prepend (position, triple, actual child).
# Checks: (a) inside a final label class, given any exact prefix, every coordinate of the next block shows <= 2 letters;
# (b) every label in use at a prefix certifies a tree below that prefix: recursively, the three triple blocks occur
#     below the prefix, and under each of them the rest of the label is certified again (same later entries).
import itertools, random
from collections import defaultdict
LET = (1, 2, 4)
def label_family(fam, nblocks):
    # lab[(prefix, i)] : dict word-suffix-from-block-i -> label (tuple of entries) for words with that prefix (len i)
    cur = {w: () for w in fam}                      # labels after processing blocks > i, keyed by full word
    inuse = defaultdict(set)                        # (prefix) -> labels in use at that prefix (before its next block)
    for w in fam: inuse[w].add(())
    for i in range(nblocks-1, -1, -1):
        groups = defaultdict(lambda: defaultdict(set))    # prefix -> label -> set of child blocks
        for w, lab in cur.items(): groups[w[:i]][lab].add(w[i])
        decision = {}
        for P, bylab in groups.items():
            for lab, S in bylab.items():
                S = sorted(S); pick = None
                width = len(S[0])
                for pos in range(width):
                    if len({c[pos] for c in S}) == 3:
                        tri = tuple(next(c for c in S if c[pos] == L) for L in LET); pick = tri; break
                decision[(P, lab)] = pick
        new = {}
        for w, lab in cur.items():
            pick = decision[(w[:i], lab)]
            new[w] = lab if pick is None else ((i, pick, w[i]),) + lab
        cur = new
        for w, lab in cur.items(): inuse[w[:i]].add(lab)
    return cur, inuse
def certifies(fam_prefixes, P, lab):
    # does the label certify a tree below prefix P?  (ignoring the 'actual child' component)
    if not lab: return P in fam_prefixes
    (i, tri, _), rest = lab[0], lab[1:]
    # need three extensions of P up to block i-1 (possibly different) ... the note: descendants agree up to block i.
    # So one common prefix Q of length i below P, with Q+(c,) carrying the certificate 'rest' for each c in tri.
    cands = [Q for Q in fam_prefixes if len(Q) == i and Q[:len(P)] == P]
    return any(all(certifies(fam_prefixes, Q + (c,), rest) for c in tri) for Q in cands)
def test(trials, nblocks, width, seed):
    rnd = random.Random(seed); blocks = list(itertools.product(LET, repeat=width))
    allw = list(itertools.product(blocks, repeat=nblocks)); bad_a = bad_b = 0; maxdepth = 0; fams = 0
    for _ in range(trials):
        fam = set(rnd.sample(allw, rnd.randint(1, min(len(allw), 40))))
        fams += 1
        lab, inuse = label_family(fam, nblocks)
        prefixes = {w[:k] for w in fam for k in range(nblocks+1)}
        # (a)
        classes = defaultdict(list)
        for w, l in lab.items(): classes[l].append(w)
        for l, ws in classes.items():
            maxdepth = max(maxdepth, len(l))
            for i in range(nblocks):
                byP = defaultdict(list)
                for w in ws: byP[w[:i]].append(w[i])
                for P, S in byP.items():
                    if any(len({c[pos] for c in S}) > 2 for pos in range(width)): bad_a += 1
        # (b)
        for P, labs in inuse.items():
            for l in labs:
                if not certifies(prefixes, P, l): bad_b += 1
    return fams, bad_a, bad_b, maxdepth
for (nb, wd, tr) in ((2, 1, 3000), (3, 1, 3000), (2, 2, 2000), (3, 2, 600)):
    print("blocks %d width %d:" % (nb, wd), "families %d, violations of (a) %d, of (b) %d, max label depth %d" % test(tr, nb, wd, 7))
