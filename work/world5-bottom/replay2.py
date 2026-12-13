"""Link 2 replay: follow Row314CompFiveLocate.pick (= take46) at a world point, then the Used terminals
(Row314AffineTerminals.Terminal over Row314CompFiveGraph.book), with exact rationals.

World d: the shortcut map on x = n/d. A world caller is a rational c with odd denominator; residues mod 2, 3 are the
2-adic / 3-adic ones (d inverted). u/m in Lean (natural floor division) is transported as (u - (u mod m))/m.
Usage: python3 -I replay2.py <lean dir>
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import compfive_data as cd

CAP = 985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864


def res(x, m):
    x = F(x)
    return x.numerator * pow(x.denominator, -1, m) % m


def label(n, d):
    seen = set()
    while n not in seen:
        seen.add(n)
        n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
    cyc = [n]
    m = n // 2 if n % 2 == 0 else (3 * n + d) // 2
    while m != n:
        cyc.append(m)
        m = m // 2 if m % 2 == 0 else (3 * m + d) // 2
    return min(cyc, key=abs)


def val(form, u):
    return form[0] + form[1] * u


class Replay:
    def __init__(self, ldir):
        self.hdr, _ = cd.load_headers(ldir)
        self.roots, self.priors, self.trees, self.choices = cd.load_selectors(ldir)
        self.book = cd.load_book(ldir, self.hdr)

    # ---- pick
    def locate(self, K, tree, n, u, path):
        """n = (constant, slope, fee) of the current node; u = its (rational) parameter."""
        kind = tree[0]
        path.append(dict(take=K, node=kind, const=n[0], slope=n[1], u=u, sign=(u > 0) - (u < 0)))
        if kind in ("two", "three"):
            m = 2 if kind == "two" else 3
            r = res(u, m)
            sub = (n[0] + n[1] * r, n[1] * m, n[2])
            return self.locate(K, tree[1 + r], sub, (u - r) / m, path)
        if kind == "leaf":
            d = self.hdr[tree[1]]
        else:
            d = self.roots[self.priors[K][tree[1]]]
        # Fits d n (checked by the kernel; re-checked here)
        assert d[0] <= n[0] and (n[0] - d[0]) % d[1] == 0 and n[1] % d[1] == 0 and d[2] <= n[2], (tree, d, n)
        p = (n[0] - d[0]) // d[1] + (n[1] // d[1]) * u
        if kind == "leaf":
            path.append(dict(take=K, node="header", index=tree[1], const=d[0], slope=d[1], fee=d[2], u=p,
                             sign=(p > 0) - (p < 0)))
            return tree[1], d, p
        J = self.priors[K][tree[1]]
        path.append(dict(take=K, node="prior->take%d" % J, const=d[0], slope=d[1], u=p, sign=(p > 0) - (p < 0)))
        return self.locate(J, self.trees[J], self.roots[J], p, path)

    def pick(self, t):
        path = []
        idx, d, p = self.locate(46, self.trees[46], self.roots[46], F(t), path)
        assert val(d, p) == 2098 + 2304 * F(t)
        return idx, d, p, path

    # ---- terminals
    def terminals(self, i, u, chain=(), out=None):
        """All Terminal book i u c, with the size inequalities of cost_at evaluated at the rational u."""
        if out is None:
            out = []
        n = self.book[i]
        c, s, fee = n["claim"]
        here = fee * val((c, s), u)
        for (g, prior) in n["edges"]:
            gf = g[0]
            gv = val(gf, u)
            if prior is None:
                out.append(dict(c=gv, path=chain + ((i, u),), le_ok=gv <= here,
                                row=gf[0] % 576 == 82 and gf[1] % 576 == 0))
            else:
                j = n["deps"][prior]
                dc, ds, dfee = self.hdr[j]
                p = (gf[0] - dc) // ds + (gf[1] // ds) * u
                ok = dfee * gv <= here
                sub = self.terminals(j, p, chain + ((i, u),), [])
                for x in sub:
                    x["le_ok"] = x["le_ok"] and ok
                out.extend(sub)
        return out


def report(R, name, d, c1):
    c1 = F(c1)
    t = (c1 - 2098) / 2304
    print("=" * 100)
    print(name, " world d =", d, " caller c1 =", c1, " t =", t)
    idx, hd, p, path = R.pick(t)
    print("  pick path (depth %d):" % len(path))
    for k, s in enumerate(path):
        extra = (" index=%d fee=%d" % (s["index"], s["fee"])) if s["node"] == "header" else ""
        print("   %2d take%-2d %-14s form=(%d,%d) u=%s sign=%+d%s" % (k, s["take"], s["node"], s["const"], s["slope"],
              s["u"], s["sign"], extra))
    first_neg = next((k for k, s in enumerate(path) if s["sign"] < 0), None)
    print("  first node with negative parameter:", first_neg)
    print("  header claim index", idx, "form", hd[:2], "fee", hd[2], " leaf parameter p =", p, " sign", (p > 0) - (p < 0))
    terms = R.terminals(idx, p)
    budget = hd[2] * c1
    print("  Used terminals: %d (with multiplicity)" % len(terms))
    seen = {}
    for x in terms:
        seen.setdefault(x["c"], x)
    rows = []
    for c, x in seen.items():
        N = c * d
        assert N.denominator == 1
        N = N.numerator
        la, lb = label(N, d), label(9 * N - d, d)
        rows.append((c, N, la, lb, x))
        print("   c=%s  world int %d  labels %d/%d %s  pos=%s  c<=fee_hdr*c1:%s  cost_at chain:%s  row82:%s  c<c1:%s  depth %d" % (
            c, N, la, lb, "TRUE " if la == lb else "FALSE", c > 0, c <= budget, x["le_ok"], x["row"], c < c1,
            len(x["path"])))
    return idx, hd, p, path, rows


if __name__ == "__main__":
    R = Replay(sys.argv[1])
    # sanity control: honest positive integers on the k = 18 sub-ray, world 1
    for tt in (0, 1, 2, 12345):
        c = 4711745930547024027442 + 8509857740691213385728 * tt
        report(R, "CONTROL integer t=%d" % tt, 1, c)
    report(R, "WORLD 5, c1 = f(2/5)", 5, F(40578445134117546908666, 5))
    report(R, "WORLD -1, c1 at t=-1", -1, F(-89018245550246711246))
