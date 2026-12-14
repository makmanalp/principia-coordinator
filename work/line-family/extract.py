#!/usr/bin/env python3 -I
"""Extract anton's 119 leaves (PowerThreadTernary/Line/Neighbours/Unwind) as data, re-validate every
chain by exact integer iteration, and write them in offset coordinates.

Reads Lean TEXT only (others' Lean is data; nothing is built or run).
usage: extract.py <dir with the .lean files> <out.json>

Offset coordinates. On the line b(n) = B0 + S n (S = 2^32 3^13) put U = T^32(9b-1) = U0 + 3^31 n.
Then T^32(b) = 9U - 16. Every chain label is an affine form in the leaf parameter t (n = r + m t)
with slope 3^j * slope(U); write it as 3^j U + c  (c in Z[1/3] when j < 0).
"""
import sys, re, json, os
from fractions import Fraction

B0 = 3512105790603346
S = 2 ** 32 * 3 ** 13


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def endpoint(form, k):
    """Affine image of form (c, s) after k shortcut steps; requires 2^k | s (as the Lean Hop.Valid)."""
    c, s = form
    assert s % (2 ** k) == 0, "slope not divisible by 2^clock"
    odd = 0
    x = c
    for _ in range(k):
        if x & 1:
            odd += 1
        x = T(x)
    return (x, 3 ** odd * (s >> k)), odd


def upper(form):
    return (9 * form[0] - 1, 9 * form[1])


def sub(f, w):
    return (f[0] + f[1] * w[0], f[1] * w[1])


def split_top(s):
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "([⟨":
            depth += 1
        elif ch in ")]⟩":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if "".join(cur).strip():
        out.append("".join(cur).strip())
    return out


def load_books(d):
    books = {}
    for fn in sorted(os.listdir(d)):
        if not fn.startswith("Row314JointCheapData"):
            continue
        txt = open(os.path.join(d, fn), encoding="utf-8").read()
        for m in re.finditer(r"def (book\w+) : List Gate := \[(.*?)\]\s*(?=\n|$)", txt, re.S):
            gates = []
            for g in re.finditer(r"⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩", m.group(2)):
                gates.append((int(g.group(1)), int(g.group(2)), int(g.group(3)), g.group(4) == "true"))
            books[m.group(1)] = gates
    paired = {}
    txt = open(os.path.join(d, "Row314FootCallerCheapCatalog.lean"), encoding="utf-8").read()
    for m in re.finditer(r"\| (of\w+) : Paired ⟨(\d+),(\d+)⟩ (book\w+)", txt):
        paired[m.group(1)] = (m.group(4), (int(m.group(2)), int(m.group(3))))
    return books, paired


FORM = r"⟨(\d+),(\d+)⟩"


def parse_token(tok, books, paired):
    tok = " ".join(tok.split())
    m = re.match(r"joint \.(\w+) (\d+) \(by decide\) " + FORM + r" (true|false) (\d+)", tok)
    if m:
        return dict(kind="J", src=f"{m.group(1)}[{m.group(2)}]", form=(int(m.group(3)), int(m.group(4))),
                    back=m.group(5) == "true", k=int(m.group(6)))
    m = re.match(r"paired \.(\w+) (\d+) \(by decide\) " + FORM + r" \.(\w+) (\d+) \(by decide\) (true|false) (\d+)", tok)
    if m:
        bk, _f = paired[m.group(1)]
        g = books[bk][int(m.group(2))]
        w = (int(m.group(3)), int(m.group(4)))
        return dict(kind="P", src=f"{m.group(1)}[{m.group(2)}]/{m.group(5)}[{m.group(6)}]",
                    form=sub((g[0], g[1]), w), back=m.group(7) == "true", k=int(m.group(8)))
    m = re.match(r"lifted " + FORM + r" \.(\w+) (\d+) \(by decide\) (true|false) (\d+)", tok)
    if m:
        w = (int(m.group(1)), int(m.group(2)))
        return dict(kind="F", src=f"lift127/{m.group(3)}[{m.group(4)}]",
                    form=sub((82 + 288 * 127, 288 * 288), w), back=m.group(5) == "true", k=int(m.group(6)))
    m = re.match(r"direct " + FORM + r" \(fun t => \.(\w+) t\) " + FORM + r" (true|false) (\d+)", tok)
    if m:
        f = (int(m.group(1)), int(m.group(2)))
        w = (int(m.group(4)), int(m.group(5)))
        return dict(kind="D", src=f"direct.{m.group(3)}", form=sub(f, w), back=m.group(6) == "true", k=int(m.group(7)))
    m = re.match(r"virtualGate \.u23748 (\d+) \(by decide\) " + FORM + r" (true|false) (\d+)", tok)
    if m:
        # Row314VirtualLocalRays.Used book729_212 18236 16384 (read from n-daddebbb9b; checked by the chain)
        g = books["book729_212"][int(m.group(1))]
        w = (int(m.group(2)), int(m.group(3)))
        return dict(kind="V", src=f"virtual.u23748[{m.group(1)}]", form=sub((g[0], g[1]), sub((18236, 16384), w)),
                    back=m.group(4) == "true", k=int(m.group(5)))
    raise ValueError("unparsed token: " + tok[:120])


def lists_in(txt):
    return {m.group(1): m.group(2) for m in
            re.finditer(r"def (\w+) : List Token := \[(.*?)\]\s*\n\s*\n", txt, re.S)}


def main(d, outp):
    books, paired = load_books(d)
    leaves = []  # (file, name, buyer form, token list text)
    t = open(os.path.join(d, "PowerThreadTernary.lean"), encoding="utf-8").read()
    L = lists_in(t)
    m = re.search(r"def first : Form := " + FORM, t)
    leaves.append(("Ternary", "first", (int(m.group(1)), int(m.group(2))), L["firstList"]))
    t = open(os.path.join(d, "PowerThreadLine.lean"), encoding="utf-8").read()
    L = lists_in(t)
    for m in re.finditer(r"def (a\d+r\d+) : Form := " + FORM, t):
        leaves.append(("Line", m.group(1), (int(m.group(2)), int(m.group(3))), L[m.group(1) + "List"]))
    for fn, bform in (("Neighbours", (3512105790603346, 20542695432781824)),
                      ("Unwind", (3512105790603346, 6847565144260608))):
        t = open(os.path.join(d, f"PowerThread{fn}.lean"), encoding="utf-8").read()
        L = lists_in(t)
        for m in re.finditer(r"theorem (c\d+r\d+)Ok : Holds B (\d+) (\d+) :=\s*leaf \(k:=32\) \(rs:=(\w+)\)", t):
            assert m.group(1) == m.group(4)
            leaves.append((fn, m.group(1), sub(bform, (int(m.group(2)), int(m.group(3)))), L[m.group(4)]))
    out = []
    nfail = 0
    for fn, name, b, body in leaves:
        r, rem = divmod(b[0] - B0, S)
        mm, rem2 = divmod(b[1], S)
        assert rem == 0 and rem2 == 0, (fn, name)
        lo, olo = endpoint(b, 32)
        up, oup = endpoint(upper(b), 32)
        assert lo == (9 * up[0] - 16, 9 * up[1]), "buyer relation is not 9U-16"
        assert up[1] == 3 ** 31 * mm
        toks = [parse_token(x, books, paired) for x in split_top(body)]
        cur = lo
        hops = []
        ok = True

        def off(label):
            q = Fraction(label[1], up[1])
            j = 0
            while q.denominator != 1 or q.numerator % 3 == 0 and q.numerator != 1:
                if q.denominator != 1:
                    q *= 3
                    j -= 1
                else:
                    q /= 3
                    j += 1
            assert q == 1, "slope ratio is not a power of 3"
            c = Fraction(label[0]) - Fraction(3) ** j * up[0]
            return j, c

        for tk in toks:
            f = tk["form"]
            a_in = upper(f) if tk["back"] else f
            a_out = f if tk["back"] else upper(f)
            ent, o_in = endpoint(a_in, tk["k"])
            ext, o_out = endpoint(a_out, tk["k"])
            if ent != cur:
                ok = False
            j1, c1 = off(ent)
            j2, c2 = off(ext)
            # price side, as PowerThreadTernary.Fits (the Floor duty is the Lean receipt, not re-derived here)
            fits = (f[0] % 2304 == 2098 and f[1] % 2304 == 0 and f[0] < 2 ** 30 * b[0] and f[1] <= 2 ** 30 * b[1]
                    and f[0] % 9 == 1 and f[1] % 9 == 0)
            if not fits:
                ok = False
            hops.append(dict(kind=tk["kind"], src=tk["src"], form=[str(f[0]), str(f[1])], back=tk["back"], k=tk["k"],
                             odd_in=o_in, odd_out=o_out, jin=j1, cin=str(c1), jout=j2, cout=str(c2)))
            cur = ext
        if cur != up:
            ok = False
        if not ok:
            nfail += 1
        out.append(dict(file=fn, name=name, r=r, m=mm, ok=ok, hops=hops))
    json.dump(out, open(outp, "w"), indent=0)
    print("leaves", len(out), "chain failures", nfail, "hops", sum(len(x["hops"]) for x in out))
    from collections import Counter
    print("kinds", Counter(h["kind"] for x in out for h in x["hops"]))
    # tiling of n by the leaves (exact Kraft sum + disjointness)
    tot = sum(Fraction(1, x["m"]) for x in out)
    dis = all((x["r"] - y["r"]) % min(x["m"], y["m"]) != 0 for i, x in enumerate(out) for y in out[:i])
    print("Kraft sum", tot, "pairwise disjoint", dis)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
