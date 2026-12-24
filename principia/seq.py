"""usage: principia seq find <terms> [--transforms] [--limit N] [--json]
       principia seq fetch [--from DIR]
       principia seq status

Identify an integer sequence in OEIS, offline (run it on any computed table before posting it).

  find    exact contiguous match of the terms (any offset; at least 5 terms) against OEIS. --transforms also tries first
          differences, partial sums, ratios, binomial and inverse binomial, Euler and Mobius (both ways), division by the gcd
          and dropping leading terms, and guesses a linear recurrence with small integer coefficients and its generating
          function. Results rank by matched length, then plain before transformed, then A-number.
  fetch   download the two OEIS bulk files (stripped.gz, names.gz) once; If-Modified-Since on refresh. oeis.org may refuse
          automated clients (Cloudflare, HTTP 403): that is not worked around. Save the two files in a browser and run
          `principia seq fetch --from DIR`.

Data (work/data/oeis, gitignored, never exported) is OEIS, CC BY-SA 4.0: every match prints its A-number and link.
"""

import argparse
import gzip
import json
import math
import os
import re
import sqlite3
import sys
import urllib.error
from collections.abc import Callable, Iterator
from email.utils import formatdate
from fractions import Fraction
from pathlib import Path
from typing import IO, Any

from principia import guard, http, paths

BASE = "https://oeis.org"
FILES = ("stripped", "names")
MIN_TERMS = 5
NAME_MAX = 100
MAX_ORDER = 30
MAX_COEFF = 1000

Fetch = Callable[[str, dict[str, str]], bytes]


def data_dir() -> Path:
    return paths.data_path("oeis_bulk")


# ---------------------------------------------------------------- fetch


def _get(url: str, headers: dict[str, str]) -> bytes:
    return http.request(url, headers={"Accept": "*/*", **headers}, timeout=120)[0]


def fetch(get: Fetch = _get, say: Callable[[str], None] = print) -> int:
    d = data_dir()
    d.mkdir(parents=True, exist_ok=True)
    for name in FILES:
        dest = d / f"{name}.gz"
        headers = {}
        if dest.exists():
            headers["If-Modified-Since"] = formatdate(dest.stat().st_mtime, usegmt=True)
        try:
            body = get(f"{BASE}/{name}.gz", headers)
        except urllib.error.HTTPError as e:
            e.close()
            if e.code == 304:
                say(f"seq: {name}.gz unchanged")
                continue
            if e.code == 403:
                say(
                    f"seq: oeis.org refused {name}.gz (HTTP 403, Cloudflare challenge); not worked around. Save "
                    f"{BASE}/stripped.gz and {BASE}/names.gz in a browser, then: ./p seq fetch --from DIR"
                )
                return 1
            raise
        if body[:1] == b"<":
            say(f"seq: {name}.gz came back as an HTML page; kept the old file")
            return 1
        _write(dest, body)
        say(f"seq: {name}.gz {len(body) / 1e6:.1f} MB")
    return 0


def _write(dest: Path, body: bytes) -> None:
    tmp = dest.with_name(f"{dest.name}.{os.getpid()}.tmp")
    tmp.write_bytes(body)
    os.replace(tmp, dest)


def import_dir(src: Path, say: Callable[[str], None] = print) -> int:
    """Copy stripped[.gz] and names[.gz] saved by hand (a browser may have unzipped them)."""
    found = {}
    for name in FILES:
        for cand in (src / f"{name}.gz", src / name):
            if cand.is_file():
                found[name] = cand
                break
        else:
            say(f"seq: no {name}.gz or {name} in {src}")
            return 1
    d = data_dir()
    d.mkdir(parents=True, exist_ok=True)
    for name, cand in found.items():
        _write(d / f"{name}.gz", cand.read_bytes())
        say(f"seq: imported {cand.name} ({cand.stat().st_size / 1e6:.1f} MB)")
    return 0


# ---------------------------------------------------------------- index


def _open_text(p: Path) -> IO[str]:
    with p.open("rb") as f:
        magic = f.read(2)
    opener = gzip.open if magic == b"\x1f\x8b" else open
    return opener(p, "rt", encoding="utf-8", errors="replace")


def _lines(p: Path) -> Iterator[tuple[int, str]]:
    """(A-number, rest) of each entry line; comment lines are skipped."""
    with _open_text(p) as f:
        for line in f:
            m = re.match(r"A(\d+) (.*)", line)
            if m:
                yield int(m[1]), m[2].strip()


def _stamp(d: Path) -> str:
    return " ".join(
        f"{s.st_size}:{s.st_mtime_ns}" for s in (os.stat(d / f"{n}.gz") for n in FILES)
    )


def _stored_stamp(p: Path) -> str | None:
    if not p.exists():
        return None
    try:
        db = sqlite3.connect(p)
        try:
            return db.execute("SELECT v FROM meta WHERE k='stamp'").fetchone()[0]
        finally:
            db.close()
    except (sqlite3.Error, TypeError):
        return None


def build(d: Path) -> Path:
    """The sqlite index (FTS5 over the terms: a phrase query is a contiguous match). Built when the files change."""
    out = d / "index.sqlite"
    stamp = _stamp(d)
    if _stored_stamp(out) == stamp:
        return out
    print("seq: indexing OEIS (once per download)...", file=sys.stderr)
    tmp = d / f"index.{os.getpid()}.tmp"
    tmp.unlink(missing_ok=True)
    db = sqlite3.connect(tmp)
    try:
        db.execute("CREATE TABLE meta(k TEXT PRIMARY KEY, v TEXT)")
        db.execute("CREATE TABLE names(a INTEGER PRIMARY KEY, name TEXT)")
        db.execute(
            "CREATE VIRTUAL TABLE seqs USING fts5(terms, tokenize=\"unicode61 tokenchars '-'\")"
        )
        db.executemany(
            "INSERT INTO seqs(rowid, terms) VALUES (?, ?)",
            (
                (a, rest.strip(",").replace(",", " "))
                for a, rest in _lines(d / "stripped.gz")
            ),
        )
        db.executemany(
            "INSERT OR REPLACE INTO names VALUES (?, ?)", _lines(d / "names.gz")
        )
        db.execute("INSERT INTO meta VALUES ('stamp', ?)", (stamp,))
        db.commit()
    finally:
        db.close()
    os.replace(tmp, out)
    return out


# ---------------------------------------------------------------- transforms


def is_trivial(t: list[int]) -> bool:
    """Constant or arithmetic progression (thousands of hits, no information)."""
    return len({b - a for a, b in zip(t, t[1:])}) <= 1


def diffs(t: list[int]) -> list[int]:
    return [b - a for a, b in zip(t, t[1:])]


def partial_sums(t: list[int]) -> list[int]:
    out, s = [], 0
    for x in t:
        s += x
        out.append(s)
    return out


def ratios(t: list[int]) -> list[int] | None:
    if any(a == 0 or b % a for a, b in zip(t, t[1:])):
        return None
    return [b // a for a, b in zip(t, t[1:])]


def binomial(t: list[int], sign: int = 1) -> list[int]:
    return [
        sum(sign ** (n - k) * math.comb(n, k) * t[k] for k in range(n + 1))
        for n in range(len(t))
    ]


def _mu(n: int) -> int:
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r = -r
        p += 1
    return -r if n > 1 else r


def _divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(t: list[int]) -> list[int]:
    """b(n) = sum_{d|n} mu(n/d) a(d), terms numbered from 1."""
    return [
        sum(_mu(n // d) * t[d - 1] for d in _divisors(n)) for n in range(1, len(t) + 1)
    ]


def inverse_mobius(t: list[int]) -> list[int]:
    return [sum(t[d - 1] for d in _divisors(n)) for n in range(1, len(t) + 1)]


def euler(t: list[int]) -> list[int]:
    """1 + sum b(n) x^n = prod (1-x^k)^(-a(k)); returns b(1..)."""
    c = [sum(d * t[d - 1] for d in _divisors(n)) for n in range(1, len(t) + 1)]
    b: list[int] = []
    for n in range(1, len(t) + 1):
        b.append((c[n - 1] + sum(c[k - 1] * b[n - k - 1] for k in range(1, n))) // n)
    return b


def inverse_euler(b: list[int]) -> list[int] | None:
    c: list[int] = []
    a: list[int] = []
    for n in range(1, len(b) + 1):
        c.append(n * b[n - 1] - sum(c[k - 1] * b[n - k - 1] for k in range(1, n)))
        v = sum(_mu(n // d) * c[d - 1] for d in _divisors(n))
        if v % n:
            return None
        a.append(v // n)
    return a


def gcd_divided(t: list[int]) -> list[int] | None:
    g = math.gcd(*t)
    return [x // g for x in t] if g > 1 else None


def variants(t: list[int], transforms: bool) -> Iterator[tuple[str, list[int]]]:
    """(label, terms) to look up: the input first, then the transformed tables worth a search."""
    yield "identity", t
    if not transforms:
        return
    made: list[tuple[str, list[int] | None]] = [
        (f"drop {k} leading", t[k:]) for k in (1, 2, 3)
    ]
    made += [
        ("first differences", diffs(t)),
        ("partial sums", partial_sums(t)),
        ("ratios", ratios(t)),
        ("binomial transform", binomial(t)),
        ("inverse binomial transform", binomial(t, -1)),
        ("Euler transform", euler(t)),
        ("inverse Euler transform", inverse_euler(t)),
        ("Mobius transform", mobius(t)),
        ("inverse Mobius transform", inverse_mobius(t)),
        ("divided by gcd", gcd_divided(t)),
    ]
    if t[0] == 1:  # a(0) = 1 convention
        made.append(("inverse Euler transform of the tail", inverse_euler(t[1:])))
    seen = [t]
    for label, u in made:
        if u is None or len(u) < MIN_TERMS or u in seen:
            continue
        if is_trivial(u) or len(set(u)) < 3:
            continue
        seen.append(u)
        yield label, u


# ---------------------------------------------------------------- recurrence


def berlekamp_massey(t: list[int]) -> tuple[list[Fraction], int]:
    """Shortest (connection polynomial, order L) with sum_i c[i] a(n-i) = 0 for all n >= L."""
    s = [Fraction(x) for x in t]
    c, b = [Fraction(1)], [Fraction(1)]
    order, m, last = 0, 1, Fraction(1)
    for n in range(len(s)):
        delta = s[n] + sum(c[i] * s[n - i] for i in range(1, len(c)))
        if delta == 0:
            m += 1
            continue
        prev = list(c)
        f = delta / last
        c += [Fraction(0)] * (len(b) + m - len(c))
        for i, x in enumerate(b):
            c[i + m] -= f * x
        if 2 * order <= n:
            order, b, last, m = n + 1 - order, prev, delta, 1
        else:
            m += 1
        if order > MAX_ORDER:
            break
    return c, order


def _poly(coeffs: list[int]) -> str:
    out = ""
    for i, c in enumerate(coeffs):
        if not c:
            continue
        x = "" if i == 0 else "x" if i == 1 else f"x^{i}"
        mag = "" if abs(c) == 1 and x else str(abs(c))
        body = f"{mag}{'*' if mag and x else ''}{x}"
        sign = "-" if c < 0 else "+"
        out += f" {sign} {body}" if out else ("-" if c < 0 else "") + body
    return out or "0"


def recurrence(t: list[int]) -> dict[str, Any] | None:
    """A linear recurrence with small integer coefficients holding on every given term, with at least two terms more
    than it takes to determine it."""
    if len(t) < MIN_TERMS or not any(t):
        return None
    c, order = berlekamp_massey(t)
    if order < 1 or order > MAX_ORDER or len(t) < 2 * order + 2:
        return None
    c = (c + [Fraction(0)] * (order + 1))[: order + 1]
    if any(x.denominator != 1 or abs(x) > MAX_COEFF for x in c):
        return None
    q = [int(x) for x in c]
    assert all(
        sum(q[i] * t[n - i] for i in range(order + 1)) == 0
        for n in range(order, len(t))
    )
    p = [sum(q[i] * t[n - i] for i in range(n + 1)) for n in range(order)]
    terms = []
    for i in range(1, order + 1):
        if q[i]:
            k = -q[i]
            mag = "" if abs(k) == 1 else f"{abs(k)}*"
            sign = "-" if k < 0 else "+"
            body = f"{mag}a(n-{i})"
            terms.append(f"{sign} {body}" if terms else ("-" if k < 0 else "") + body)
    return {
        "order": order,
        "coefficients": [-x for x in q[1:]],
        "formula": f"a(n) = {' '.join(terms) or '0'} for n >= {order} (n from 0)",
        "gf": f"({_poly(p)}) / ({_poly(q)})",
    }


# ---------------------------------------------------------------- find


def _align(seq: list[str], q: list[str]) -> tuple[int, int] | None:
    """(offset in seq, matched terms): q occurs at offset, or runs on past the last stored term."""
    best = None
    for p in range(len(seq) - MIN_TERMS + 1):
        m = min(len(q), len(seq) - p)
        if m >= MIN_TERMS and seq[p : p + m] == q[:m]:
            if m == len(q):
                return p, m
            if best is None or m > best[1]:
                best = p, m
    return best


def _search(db: sqlite3.Connection, t: list[int]) -> Iterator[tuple[int, int, int]]:
    q = [str(x) for x in t]
    phrase = '"' + " ".join(q[:MIN_TERMS]) + '"'
    for a, terms in db.execute(
        "SELECT rowid, terms FROM seqs WHERE seqs MATCH ? ORDER BY rowid", (phrase,)
    ):
        hit = _align(terms.split(" "), q)
        if hit:
            yield a, *hit


def find(t: list[int], transforms: bool = False, limit: int = 10) -> dict[str, Any]:
    res: dict[str, Any] = {"terms": len(t), "matches": [], "total": 0, "notes": []}
    if transforms:
        rec = recurrence(t)
        if rec:
            res["recurrence"] = rec
    if len(t) < MIN_TERMS:
        res["notes"].append(f"need at least {MIN_TERMS} terms")
        return res
    if is_trivial(t):
        res["notes"].append(
            "trivial (constant or arithmetic progression): not searched"
        )
        return res
    db = sqlite3.connect(build(data_dir()))
    try:
        hits: dict[int, tuple[int, int, int, str, int]] = {}
        for rank, (label, u) in enumerate(variants(t, transforms)):
            for a, offset, m in _search(db, u):
                key = (-m, rank, a, label, offset)
                if a not in hits or key < hits[a]:
                    hits[a] = key
        res["total"] = len(hits)
        for key in sorted(hits.values())[:limit]:
            neg, rank, a, label, offset = key
            row = db.execute("SELECT name FROM names WHERE a=?", (a,)).fetchone()
            name = row[0] if row else ""
            if len(name) > NAME_MAX:
                name = name[: NAME_MAX - 3] + "..."
            res["matches"].append(
                {
                    "id": f"A{a:06d}",
                    "name": name,
                    "transform": label,
                    "offset": offset,
                    "matched": -neg,
                    "url": f"{BASE}/A{a:06d}",
                }
            )
    finally:
        db.close()
    return res


def render(res: dict[str, Any]) -> str:
    out = []
    rec = res.get("recurrence")
    if rec:
        out.append(f"recurrence (guess, exact on all terms): {rec['formula']}")
        out.append(f"  g.f. {rec['gf']}")
    out += [f"seq: {n}" for n in res["notes"]]
    for m in res["matches"]:
        out.append(
            f"{m['id']}  [{m['transform']}, at term {m['offset']}, {m['matched']} terms]  {m['name']}  {m['url']}"
        )
    if res["matches"]:
        extra = res["total"] - len(res["matches"])
        out.append(
            (f"(+{extra} more, --limit) " if extra > 0 else "")
            + "OEIS data: CC BY-SA 4.0"
        )
    elif not res["notes"]:
        out.append("seq: no OEIS match")
    return "\n".join(out)


def parse_terms(args: list[str]) -> list[int]:
    words = [
        w for w in re.split(r"[\s,;\[\](){}]+", " ".join(args)) if w not in ("", "...")
    ]
    return [int(w) for w in words]


def main(argv: list[str] | None = None) -> int:
    argv = sys.argv[1:] if argv is None else list(argv)
    # argparse would read "-1,2,3" as an option
    argv = [" " + a if re.match(r"-\d", a) else a for a in argv]
    ap = argparse.ArgumentParser(prog="principia seq", usage=__doc__)
    ap.add_argument("verb", choices=["find", "fetch", "status"])
    ap.add_argument("terms", nargs="*")
    ap.add_argument("--transforms", action="store_true")
    ap.add_argument("--limit", type=int, default=10)
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--from", dest="src")
    a = ap.parse_intermixed_args(argv)
    d = data_dir()
    have = all((d / f"{n}.gz").exists() for n in FILES)
    if a.verb == "status":
        for n in FILES:
            p = d / f"{n}.gz"
            print(
                f"{p}: "
                + (f"{p.stat().st_size / 1e6:.1f} MB" if p.exists() else "missing")
            )
        return 0
    if a.verb == "fetch" or (a.verb == "find" and have):
        if guard.free_gb(str(d if d.exists() else paths.data_root())) < 1:
            need_build = a.verb == "fetch" or _stored_stamp(
                d / "index.sqlite"
            ) != _stamp(d)
            if need_build:
                print(
                    "seq: under 1 GB free disk; not writing OEIS data", file=sys.stderr
                )
                return 1
    if a.verb == "fetch":
        return import_dir(Path(a.src.strip()).expanduser()) if a.src else fetch()
    try:
        t = parse_terms(a.terms)
    except ValueError as e:
        print(f"seq: terms must be integers ({e})", file=sys.stderr)
        return 2
    if not t:
        print("seq: give the terms, e.g. ./p seq find 1,2,4,8,16", file=sys.stderr)
        return 2
    if not have:
        print("seq: no OEIS data yet; run ./p seq fetch", file=sys.stderr)
        return 1
    res = find(t, a.transforms, max(a.limit, 1))
    print(json.dumps(res) if a.json else render(res))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
