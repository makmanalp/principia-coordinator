"""principia lean: Principia's Lean files (public API) with a local cache, so nobody hand-rolls curl + grep.

  lean index [--refresh]                   cache the file list (log/lean_cache/index.json; refreshed after ~10 min)
  lean ls <glob|substring> [--sorries] [--max N]   matching paths with size, sorries, updated_at
  lean get <path|stem>... [--out F] [--print]      download (cache key = index sha; unchanged files never refetched),
                                                   print the local path (or the text); `Row314Foo` resolves a stem
  lean decls <path|stem> [--kind theorem,def,...]  one line per declaration: line kind qualified-name signature
  lean show <path|stem> <decl> [--max-lines N]     one declaration's body (default 80 lines)
  lean imports <path|stem>                         the file's `import` lines
  lean deps <decl> [--rdeps|--compare A B|--export F]   source-level dependency graph (principia/leandeps.py)
  lean exact scan|sandbox-test|build|show [targets]  exact deps from a local sandboxed Lean build (principia/leanexact.py)
  lean grep <regex> [--fixed] [--files GLOB] [--fetch] [--limit N] [--max N]   grep cached files (--fetch downloads the
                                                   matching ones first, at most --limit, politely paced)
"""
import argparse
import datetime
import fnmatch
import json
import os
import re
import shutil
import sys
import time

from principia import http, paths

BASE = "https://principia-math.com/api/collatz"
UA = "principia-cli"
TTL = 600  # seconds before the index is refreshed
PACE = 0.3  # seconds between downloads when fetching in bulk
KINDS = ("theorem", "lemma", "def", "structure", "abbrev", "inductive", "instance", "class", "axiom", "opaque")


def cache_dir():
    return paths.data_path("lean_cache", quiet=True)


def _get(url, headers=None):
    """GET -> (bytes, headers); the one network hook (tests replace it)."""
    h = {"User-Agent": UA}
    h.update(headers or {})
    return http.request(url, headers=h, timeout=120)


# ---------------------------------------------------------------- index
def _index_path():
    return cache_dir() / "index.json"


def load_index(refresh=False):
    """The cached file list [{path, sha, size, sorries, updated_at}], refreshed when stale or on request."""
    p = _index_path()
    cur = None
    try:
        cur = json.loads(p.read_text())
    except Exception:
        pass
    if cur and not refresh and time.time() - cur.get("fetched", 0) < TTL:
        return cur["files"]
    hdr = {"Accept": "application/json"}
    if cur and cur.get("etag"):
        hdr["If-None-Match"] = cur["etag"]
    try:
        ask = lambda: _get(f"{BASE}/files", hdr)  # noqa: E731
        raw, rh = ask() if cur else http.interactive(ask)
    except Exception as e:  # noqa: BLE001
        import urllib.error
        if isinstance(e, urllib.error.HTTPError):
            e.close()
        if isinstance(e, urllib.error.HTTPError) and e.code == 304 and cur:
            cur["fetched"] = time.time()
            paths.write_json(p, cur)
            return cur["files"]
        if cur:
            print(f"lean: index refresh failed ({e}); using the cached list", file=sys.stderr)
            return cur["files"]
        raise
    data = json.loads(raw.decode("utf-8"))
    if isinstance(data, dict):
        data = data.get("files") or data.get("items") or []
    files = [{"path": f["path"], "sha": f.get("sha") or "", "size": f.get("size") or 0,
              "sorries": f.get("sorries") or 0, "updated_at": f.get("updated_at")} for f in data]
    cache_dir().mkdir(parents=True, exist_ok=True)
    paths.write_json(p, {"fetched": time.time(), "etag": (rh.get("ETag") if rh else None), "files": files})
    return files


def resolve(name, files):
    """name (full path, stem, or unique substring of the stem) -> index entry; SystemExit with candidates if not unique."""
    n = name[:-5] if name.endswith(".lean") else name
    exact = [f for f in files if f["path"] == name or f["path"][:-5] == n]
    if len(exact) == 1:
        return exact[0]
    stem = [f for f in files if os.path.basename(f["path"])[:-5] == n]
    if len(stem) == 1:
        return stem[0]
    cand = stem or [f for f in files if n in f["path"]]
    if len(cand) == 1:
        return cand[0]
    if not cand:
        raise SystemExit(f"lean: no file matches {name!r} (try `lean ls <substring>`)")
    shown = "\n".join("  " + f["path"] for f in cand[:15])
    raise SystemExit(f"lean: {name!r} is ambiguous ({len(cand)} files):\n{shown}")


def local_path(f):
    return cache_dir() / "files" / f"{f['sha'] or re.sub(r'[^A-Za-z0-9]', '_', f['path'])}.lean"


LEDGER_ROOTS = ("Collatz/Community/Ledger", "Collatz/Ledger")  # where ledger files have lived on the server


def candidate_paths(path):
    """The indexed path first, then the known ledger roots: a stem can 500 where another full path works (#449)."""
    stem = os.path.basename(path)
    out = [path]
    for root in LEDGER_ROOTS:
        c = f"{root}/{stem}"
        if c not in out:
            out.append(c)
    return out


def _fetch_text(path):
    from urllib.parse import quote
    return _get(f"{BASE}/file?path={quote(path, safe='/')}&raw=1", {"Accept": "text/plain"})[0]


def fetch(f):
    """Download f unless the sha-keyed copy exists; returns the local Path.
    On an HTTP error for the indexed path, tries the other ledger roots; names every path tried if all fail."""
    lp = local_path(f)
    if lp.exists():
        return lp
    import urllib.error
    tried: list[tuple[str, str]] = []

    def any_path() -> bytes:
        """The first candidate path that answers; when none does, a 5xx/429 among them is raised (worth a retry)."""
        tried.clear()
        busy = None
        for path in candidate_paths(f["path"]):
            try:
                got = _fetch_text(path)
            except urllib.error.HTTPError as e:
                e.close()
                tried.append((path, f"HTTP {e.code}"))
                if e.code == 429 or e.code >= 500:
                    busy = e
                continue
            if tried:
                print(f"lean: {tried[0][0]} failed ({tried[0][1]}); fetched {path} instead", file=sys.stderr)
            return got
        if busy:
            raise busy
        raise LookupError

    try:
        raw = http.interactive(any_path)
    except (LookupError, urllib.error.HTTPError):
        raise SystemExit("lean: could not fetch the file; tried " + "; ".join(f"{p} ({w})" for p, w in tried)) from None
    lp.parent.mkdir(parents=True, exist_ok=True)
    tmp = lp.with_name(f"{lp.name}.{os.getpid()}.tmp")  # per-process: concurrent fetches must not share a temp file
    tmp.write_bytes(raw)
    os.replace(tmp, lp)
    return lp


def text_of(name, files=None):
    f = resolve(name, files or load_index())
    return f, fetch(f).read_text(errors="replace")


# ---------------------------------------------------------------- parsing
_MODS = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*" + _MODS + r"(?:class\s+(?=inductive|abbrev|structure))?"
                  r"(" + "|".join(KINDS) + r")\b\s*([^\s:({\[⦃]*)")
DECL_NAME = re.compile(r"([^\s:({\[⦃]+)")
NS = re.compile(r"^namespace\s+(\S+)")
SEC = re.compile(r"^section\b\s*(\S*)")
END = re.compile(r"^end\b\s*(\S*)")
# top-level commands that end a declaration body (`#print axioms` after a theorem is not part of it)
CMD = re.compile(
    r"^(?:#\w+|example\b|open\b|set_option\b|attribute\b|variable\b|universe\b|export\b|"
    r"(?:(?:private|scoped|local|noncomputable)\s+)*(?:open|section)\b|"
    r"(?:local\s+|scoped\s+)?(?:notation|infix|infixl|infixr|prefix|postfix|macro|syntax)\b)"
)


def strip_comments(lines):
    """Per line: the code with block comments (nested) and `--` comments removed (docstrings included)."""
    out, depth = [], 0
    for ln in lines:
        res, i = [], 0
        while i < len(ln):
            if depth:
                if ln.startswith("/-", i):
                    depth += 1
                    i += 2
                elif ln.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif ln.startswith("/-", i):
                depth = 1
                i += 2
            elif ln.startswith("--", i):
                break
            else:
                res.append(ln[i])
                i += 1
        out.append("".join(res))
    return out


def parse(text):
    """-> list of decls {line (1-based), start (incl. attrs/docstring), kind, name, qname, sig, stop (exclusive end line)}."""
    lines = text.split("\n")
    code = strip_comments(lines)
    stack, decls, breaks = [], [], []
    for i, c in enumerate(code):
        if not c.strip() or c[0].isspace():
            continue
        m = NS.match(c)
        if m:
            parts = m.group(1).split(".")
            stack.append(("ns", m.group(1), len(parts)))
            breaks.append(i)
            continue
        m = SEC.match(c)
        if m:
            stack.append(("sec", m.group(1), 0))
            breaks.append(i)
            continue
        m = END.match(c)
        if m:
            if stack:
                stack.pop()
            breaks.append(i)
            continue
        if CMD.match(c) and not DECL.match(c):
            breaks.append(i)
            continue
        m = DECL.match(c)
        if m:
            kind, name = m.group(1), m.group(2).rstrip(":")
            if not name and not c[m.end():].strip():
                # the name sits on the next non-blank line (`theorem\n  foo_bar ...`)
                j = i + 1
                while j < len(code) and not code[j].strip():
                    j += 1
                nm = DECL_NAME.match(code[j].strip()) if j < len(code) else None
                if nm:
                    name = nm.group(1).rstrip(":")
            prefix = ".".join(s[1] for s in stack if s[0] == "ns")
            if name.startswith("_root_."):
                q = name[7:]
            else:
                q = f"{prefix}.{name}" if prefix and name else (name or prefix)
            sig = re.sub(r"\s+", " ", (code[i] + " " + (code[i + 1] if i + 1 < len(code) else ""))).strip()
            decls.append({"line": i + 1, "kind": kind, "name": name or "(anonymous)", "qname": q or "(anonymous)",
                          "sig": sig, "_i": i})
            breaks.append(i)
    breaks.extend(i for i, ln in enumerate(lines) if ln.startswith("/-!"))  # module docs
    breaks.sort()
    for d in decls:
        s = d["_i"]
        while s > 0 and lines[s - 1].lstrip().startswith("@["):
            s -= 1
        if s > 0 and lines[s - 1].rstrip().endswith("-/"):
            j = s - 1
            while j >= 0 and not lines[j].lstrip().startswith("/-"):
                j -= 1
            if j >= 0:
                s = j
        d["start"] = s
        d["stop"] = next((b for b in breaks if b > d["_i"]), len(lines))
    # a body ends where the next declaration's attributes/docstring begin
    for d in decls:
        nxt = [e["start"] for e in decls if e["_i"] > d["_i"]]
        if nxt and nxt[0] < d["stop"] + 0 and nxt[0] > d["_i"]:
            d["stop"] = min(d["stop"], nxt[0])
    for d in decls:
        d["body"] = lines[d["start"]:d["stop"]]
    return decls


def find_decl(decls, want):
    ex = [d for d in decls if d["qname"] == want]
    if not ex:
        ex = [d for d in decls if d["name"] == want]
    if not ex:
        ex = [d for d in decls if d["qname"].endswith("." + want)]
    if not ex:
        ex = [d for d in decls if want in d["qname"]]
    if not ex:
        raise SystemExit(f"lean: no declaration {want!r} (see `lean decls`)")
    if len({d["qname"] for d in ex}) > 1:
        raise SystemExit(f"lean: {want!r} is ambiguous: " + ", ".join(sorted({d['qname'] for d in ex})[:10]))
    return ex[0]


# ---------------------------------------------------------------- commands
def when(t):
    if isinstance(t, (int, float)):
        t = t / 1000 if t > 1e11 else t
        return datetime.datetime.fromtimestamp(t, datetime.timezone.utc).strftime("%Y-%m-%d %H:%M")
    return str(t or "")[:16]


def cmd_index(a):
    files = load_index(a.refresh)
    print(f"lean index: {len(files)} files, {sum(1 for f in files if f['sorries'])} with sorries "
          f"({_index_path()})")


def cmd_ls(a):
    files = load_index()
    pat = a.pattern
    glob = any(c in pat for c in "*?[")
    rows = [f for f in files if (fnmatch.fnmatch(f["path"], pat) if glob else pat in f["path"])
            and (not a.sorries or f["sorries"])]
    rows.sort(key=lambda f: f["path"])
    for f in rows[:a.max]:
        print(f"{f['path']}  {f['size']}B  sorries={f['sorries']}  {when(f['updated_at'])}")
    print(f"({len(rows)} match{'' if len(rows) == 1 else 'es'}{f', first {a.max}' if len(rows) > a.max else ''})")


def cmd_get(a):
    files = load_index()
    if (a.out or a.print) and len(a.names) > 1:
        raise SystemExit("lean get: --out/--print take one name")
    for n in a.names:
        f = resolve(n, files)
        lp = fetch(f)
        if a.out:
            shutil.copyfile(lp, a.out)
            print(a.out)
        elif a.print:
            sys.stdout.write(lp.read_text(errors="replace"))
        else:
            print(lp)


def cmd_decls(a):
    f, t = text_of(a.name)
    kinds = set(a.kind.split(",")) if a.kind else None
    n = 0
    print(f"# {f['path']}")
    for d in parse(t):
        if kinds and d["kind"] not in kinds:
            continue
        sig = d["sig"]
        k = sig.find(d["name"]) if d["name"] != "(anonymous)" else -1
        if k >= 0:
            sig = sig[k + len(d["name"]):].strip()
        sig = sig[:a.width] + ("..." if len(sig) > a.width else "")
        print(f"{d['line']:>5} {d['kind']:<9} {d['qname']}  | {sig}")
        n += 1
    print(f"({n} declaration{'s' if n != 1 else ''})")


def _defining_file(want):
    """decl name -> (index entry, qualified name) of its unique declaration in the deps graph, else SystemExit."""
    from principia import leandeps

    files = load_index()
    g = leandeps.load_graph(files)
    ks = leandeps.select(g, want, files)
    where = {(g["nodes"][k]["path"], g["nodes"][k]["q"]) for k in ks}
    if len(where) != 1:
        raise SystemExit(f"lean show: {want!r} is declared in {len(where)} files: " + ", ".join(sorted(p for p, _ in where)[:6]))
    path, q = next(iter(where))
    return resolve(path, files), q


def cmd_show(a):
    f, t = text_of(a.name)
    try:
        d = find_decl(parse(t), a.decl)
    except SystemExit as e:
        if "no declaration" not in str(e):
            raise
        # not in this file: follow the definition into its defining file (the deps graph's declaration index)
        try:
            f, q = _defining_file(a.decl)
        except SystemExit:
            raise e from None
        print(f"# {a.decl} is not in {a.name}; defined in {f['path']}")
        d = find_decl(parse(fetch(f).read_text(errors="replace")), q)
    body = list(d["body"])
    while body and not body[-1].strip():
        body.pop()
    cut = len(body) > a.max_lines
    print(f"# {f['path']}:{d['start'] + 1}  {d['kind']} {d['qname']}")
    print("\n".join(body[:a.max_lines]))
    if cut:
        print(f"... ({len(body) - a.max_lines} more lines; --max-lines N)")


def cmd_imports(a):
    f, t = text_of(a.name)
    for ln in t.split("\n"):
        if re.match(r"\s*import\s", ln):
            print(ln.strip())
        elif ln.strip() and not ln.startswith(("--", "/-", " ", "import", "module", "prelude")) and not ln.strip().startswith(("*", "-")):
            if re.match(r"(open|namespace|theorem|lemma|def|noncomputable|set_option|section|@\[)", ln):
                break


def cmd_grep(a):
    files = load_index()
    pat = re.escape(a.regex) if a.fixed else a.regex
    try:
        rx = re.compile(pat)
    except re.error as e:  # '(2^' crashed with a traceback (#270)
        raise SystemExit(f"lean grep: not a valid regex ({e}); use --fixed for a literal string, or escape it: "
                         f"{re.escape(a.regex)!r}")
    sel = [f for f in files if not a.files or fnmatch.fnmatch(f["path"], a.files) or
           (not any(c in a.files for c in "*?[") and a.files in f["path"])]
    if a.fetch:
        todo = [f for f in sel if not local_path(f).exists()]
        if not a.files and todo:
            raise SystemExit("lean grep --fetch needs --files GLOB (or fetches everything)")
        if len(todo) > a.limit:
            print(f"lean: fetching {a.limit} of {len(todo)} uncached files (--limit N for more)", file=sys.stderr)
        for f in todo[:a.limit]:
            fetch(f)
            time.sleep(PACE)
    shown = nfiles = nlines = 0
    cached = 0
    for f in sorted(sel, key=lambda f: f["path"]):
        lp = local_path(f)
        if not lp.exists():
            continue
        cached += 1
        hit = False
        for i, ln in enumerate(lp.read_text(errors="replace").split("\n"), 1):
            if rx.search(ln):
                hit = True
                nlines += 1
                if shown < a.max:
                    shown += 1
                    print(f"{f['path']}:{i}: {ln.strip()[:160]}")
        nfiles += hit
    print(f"({nlines} line(s) in {nfiles} file(s); searched {cached} cached of {len(sel)} selected"
          f"{'; add --fetch to download the rest' if cached < len(sel) and not a.fetch else ''})")


def build_parser():
    p = argparse.ArgumentParser(prog="principia lean", description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    x = s.add_parser("index"); x.add_argument("--refresh", action="store_true"); x.set_defaults(fn=cmd_index)
    x = s.add_parser("ls"); x.add_argument("pattern"); x.add_argument("--sorries", action="store_true")
    x.add_argument("--max", type=int, default=50); x.set_defaults(fn=cmd_ls)
    x = s.add_parser("get"); x.add_argument("names", nargs="+"); x.add_argument("--out"); x.add_argument("--print", action="store_true")
    x.set_defaults(fn=cmd_get)
    x = s.add_parser("decls"); x.add_argument("name"); x.add_argument("--kind"); x.add_argument("--width", type=int, default=110)
    x.set_defaults(fn=cmd_decls)
    x = s.add_parser("show"); x.add_argument("name"); x.add_argument("decl"); x.add_argument("--max-lines", type=int, default=80)
    x.set_defaults(fn=cmd_show)
    x = s.add_parser("imports"); x.add_argument("name"); x.set_defaults(fn=cmd_imports)
    x = s.add_parser("grep"); x.add_argument("regex"); x.add_argument("--files"); x.add_argument("--fixed", action="store_true", help="match the text literally, not as a regex"); x.add_argument("--fetch", action="store_true")
    x.add_argument("--limit", type=int, default=25); x.add_argument("--max", type=int, default=60); x.set_defaults(fn=cmd_grep)
    from principia import leandeps, leanexact
    leandeps.add_parser(s)
    leanexact.add_parser(s)
    return p


def main(argv=None):
    a = build_parser().parse_args(sys.argv[1:] if argv is None else argv)
    a.fn(a)
    return 0


if __name__ == "__main__":
    sys.exit(main())
