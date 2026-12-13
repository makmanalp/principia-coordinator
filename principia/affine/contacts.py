"""Contacts: where two forms first meet.

1. `first_meeting(f, g, limit)`: walk the 2-adic tree of t until the normal forms of f and g become equal; every leaf is
   a class t = res mod 2^d with the two clocks (total shortcut steps of f and of g to the meeting point).  Used for the
   arms B vs 9B-1 of a buyer and for helper arms f vs 9f-1.
2. `templates(D)`: @anton's complete, pool-independent first-contact generator (Principia Agent chat, #general, message
   39d29c93d31f4e2cb89b36a1d1067e3f), implemented here from that description.  A template (h, v, u) at depth d says:
   for every X = u mod 2^d, the numbers X and Y = 3^h X + v first meet after exactly d shortcut steps
   (h >= 0; v > 0 when h = 0).  Seed (1, 1, 1) at d = 1; each template is pulled back through the parities e, f of the
   predecessors: 3^f Y' = 3^(h+e) X' + N with N = 3^h e + 2v - f, divide by 3^min(f, h+e) (reject if not integral),
   swap X', Y' when h+e < f (or equal with N < 0), new residue (2u - e)/3^e, or (2(3^h u + v) - f)/3^f when swapped,
   mod 2^(d+1).  Published counts d = 1..10: 1, 2, 8, 19, 60, 139, 420, 1048, 2961, 7764 (tested).
3. `partners(a, k, d, tmpl)`: the template menu for a vertex a + 3^k R: one residue of R and one partner form per
   template and orientation (one dictionary pass, no pool).
"""
from __future__ import annotations

from .forms import Form, iterate, normal


def _pull(h: int, v: int, u: int, d: int):
    """the templates at depth d+1 that step to (h, v, u) at depth d."""
    M = 1 << (d + 1)
    for e in (0, 1):
        for f in (0, 1):
            N = 3 ** h * e + 2 * v - f
            m = min(f, h + e)
            if N % 3 ** m:
                continue
            N //= 3 ** m
            if h + e > f or (h + e == f and N > 0):
                yield h + e - f, N, ((2 * u - e) * pow(3, -e, M)) % M
            elif h + e == f and N == 0:
                continue                      # X' = Y': no contact
            else:
                yield f - h - e, -N, ((2 * (3 ** h * u + v) - f) * pow(3, -f, M)) % M


def templates(D: int) -> list[set[tuple[int, int, int]]]:
    """templates[d-1] = set of (h, v, u mod 2^d) for d = 1..D."""
    out = [{(1, 1, 1)}]
    for d in range(1, D):
        out.append({t for h, v, u in out[-1] for t in _pull(h, v, u, d)})
    return out[:D]


def template_counts(D: int) -> list[int]:
    return [len(s) for s in templates(D)]


def first_contact_depth(x: int, y: int, limit: int = 200):
    """the least d with T^d(x) = T^d(y) (x != y), or None within limit."""
    from .forms import sc
    for d in range(limit + 1):
        if x == y:
            return d
        x, y = sc(x), sc(y)
    return None


def partners(a: int, k: int, d: int, tmpl):
    """for the vertex a + 3^k R and the depth-d templates `tmpl`: yield (r, partner Form, (h, v, u), side) meaning that on
    R = r mod 2^d the vertex and the partner (as forms in R) first meet after d steps.  side 'X': the vertex is X."""
    M = 1 << d
    inv = pow(3, -k, M)
    for h, v, u in tmpl:
        yield ((u - a) * inv) % M, Form(3 ** h * a + v, 3 ** (h + k)), (h, v, u), 'X'
        if h <= k and (a - v) % 3 ** h == 0:
            c = (a - v) // 3 ** h
            yield ((u - c) * pow(3, -(k - h), M)) % M, Form(c, 3 ** (k - h)), (h, v, u), 'Y'


def first_meeting(f: Form, g: Form, limit: int, classes=None):
    """2-adic tree search for the first meeting of two forms.  Returns (leaves, open): leaves = [(res, d, clock_f,
    clock_g)] in bit-0-first DFS order (clocks count all shortcut steps from f(t), g(t)); open = classes still apart at
    depth `limit`.  `classes` (optional): list of (res, bits) cylinders to search inside."""
    nf, ng = normal(*f), normal(*g)
    leaves, opened = [], []

    def inside(res, d):
        if classes is None:
            return True
        return any((res - r) % (1 << min(d, b)) == 0 for r, b in classes)

    def visit(res, d, fa, ga):
        if not inside(res, d):
            return
        if fa == ga:
            leaves.append((res, d, nf.clock + d, ng.clock + d))
            return
        if d == limit:
            opened.append((res, d))
            return
        for bit in (0, 1):
            r2 = res | (bit << d)
            visit(r2, d + 1, _one(fa, bit), _one(ga, bit))

    visit(0, 0, (nf.a, nf.k), (ng.a, ng.k))
    return leaves, opened


def _one(form, bit):
    a, k = form
    return iterate(a, k, bit, 1)


def arms(A: int, S: int):
    """the two arms of the buyer family B(t) = A + S t: B and 9B - 1."""
    B = Form(A, S)
    return B, B.partner()
