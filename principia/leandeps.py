"""principia lean deps: a source-level dependency graph over the cached Lean ledger files.

  lean deps <decl> [--depth N]            direct and transitive dependencies of a declaration
  lean deps --rdeps <decl> [--depth N]    its users (reverse dependencies)
  lean deps --compare A B                 shared transitive core, A-only, B-only, Jaccard, containment
  lean deps --export FILE.jsonl           all edges as {"src","dst"} with ids lean:collatz:<qualified name>
  lean deps --stats                       graph size
  lean deps --exact [<decl>|--compare A B|--rdeps]   the same on the exact graph (`lean exact build`, leanexact.py)
  lean deps --vs-text                     precision/recall of these source-level edges against the exact graph

<decl> is a declaration name (qualified, or a unique suffix), a file (path or stem: all its declarations), or a
comma-separated list of those (their union). Only files already in the cache (`lean get`) are read; nothing is fetched.

Approximation (source text, no Lean environment). A declaration's references are the identifier tokens in its
docstring-stripped statement and body (comments removed) that resolve to a declared name of the cached files:
  * the token and its dotted prefixes are tried (`foo.bar.1` -> `foo.bar` -> `foo`);
  * each candidate is looked up under the enclosing `namespace` prefixes (innermost first), then, as one level (an
    overload: all hits kept, narrowed by file and imports), as written and under the active `open` namespaces (file-level, section-level and `open X in` for the next declaration; `open X (a b)` and `hiding`
    are treated as `open X`), then as written; `_root_.` skips the prefixes;
  * several declarations with one qualified name: the same file wins, then a directly imported file, else all of them;
  * dot-notation on locals (`U.foo`, `U : SomeStruct`; `U.state.denominator` also tries `denominator`): when nothing
    else resolves, the token minus its first segment is matched against declared names `<P>.foo` whose namespace P is
    in scope: declared in this file or a direct import (a name's parent, or a structure/def/inductive itself), or the
    enclosing/opened namespaces. Plain lowercase tails are allowed then. Up to 3 in-scope candidates are all kept
    (one in the same file wins); more give no edge (`ambiguous`). Edge: `resolved_by: "suffix"`. With nothing in
    scope, a unique global match of a specific tail (underscore, capital or dot) is a fallback edge,
    `resolved_by: "suffix-global"` (also in the graph's `suffix_global`);
  * a name declared in several files has the key `q@File` (`q` for the first): edges, `--export` ids and `--compare`
    all use that key, so the copies keep separate edges;
  * not modelled: `variable`, `export`, `alias`, `private` name mangling, `local notation`, macros and tactics that name lemmas
    indirectly (`simp [foo]` IS seen, `grind` and `decide` are not). A local variable named like a declaration
    (rare in this ledger) gives a false edge. Mathlib/core references are not edges; the dotted or snake_case tokens
    that resolved to nothing are kept per declaration as `unresolved` (`lean deps <decl>` prints them).
The graph is cached in the lean cache dir as deps-<key>.json; the key hashes the (path, sha) of the cached files, so it
rebuilds when a file changes or more files are cached.
"""

import argparse
import hashlib
import json
import re
import sys
from collections import deque
from pathlib import Path
from typing import Any

from principia import leanfiles, paths

ID_PREFIX = "lean:collatz:"
TOKEN = re.compile(r"[^\W\d][\w'!?.]*")
OPEN = re.compile(r"^(?:(?:private|scoped|protected)\s+)*open\s+(.*?)(\s+in)?\s*$")
IMPORT = re.compile(r"^import\s+(\S+)")
_PAREN = re.compile(r"\(.*?\)|\bhiding\b.*|\brenaming\b.*|\bscoped\b")
_SKIP = {
    "fun",
    "by",
    "at",
    "with",
    "from",
    "have",
    "show",
    "let",
    "in",
    "if",
    "then",
    "else",
    "match",
    "do",
    "this",
}
_TYPE_KINDS = {"structure", "inductive", "class", "abbrev", "def"}
_MAX_SCOPED = (
    3  # in-scope candidates for one `x.foo` kept together when none is in the same file
)
_SPECIFIC = re.compile(
    r"[_A-Z]|\."
)  # a suffix specific enough to trust: snake_case, camelCase or dotted
GRAPH_VERSION = 7  # bump when resolution changes (invalidates cached graphs)
Graph = dict[str, Any]


def _uses_open(line: str) -> tuple[list[str], bool] | None:
    m = OPEN.match(line.strip()) if line and not line[0].isspace() else None
    if not m:
        return None
    body = _PAREN.sub(" ", m.group(1))
    return [t for t in body.split() if re.match(r"^[^\W\d]", t)], bool(m.group(2))


def _scopes(code: list[str]) -> dict[int, tuple[tuple[str, ...], tuple[str, ...]]]:
    """Line index of each declaration -> (namespace parts, open namespaces innermost first)."""
    stack: list[tuple[str, list[str], int]] = []  # kind, opens, ns depth
    out: dict[int, tuple[tuple[str, ...], tuple[str, ...]]] = {}
    ns: list[str] = []
    pending: list[str] = []
    base_opens: list[str] = []
    for i, c in enumerate(code):
        if not c.strip() or c[0].isspace():
            continue
        m = leanfiles.NS.match(c)
        if m:
            parts = m.group(1).split(".")
            ns.extend(parts)
            stack.append(("ns", [], len(parts)))
            continue
        if leanfiles.SEC.match(c):
            stack.append(("sec", [], 0))
            continue
        if leanfiles.END.match(c):
            if stack:
                kind, opens, n = stack.pop()
                if kind == "ns":
                    del ns[len(ns) - n :]
                for _ in opens:
                    base_opens.pop()
            continue
        o = _uses_open(c)
        if o:
            names, is_in = o
            if is_in:
                pending.extend(names)
            else:
                base_opens.extend(names)
                if stack:
                    stack[-1][1].extend(names)
            continue
        if leanfiles.DECL.match(c):
            out[i] = (tuple(ns), tuple(reversed(base_opens)) + tuple(pending))
            pending = []
    return out


def _lean_path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def build_graph(files: list[dict[str, Any]]) -> Graph:
    """Parse the cached files of `files` (index entries) and resolve references. -> graph dict."""
    nodes: dict[str, dict[str, Any]] = {}
    by_q: dict[str, list[str]] = {}
    raw: list[
        tuple[
            str, str, int, int, list[str], tuple[str, ...], tuple[str, ...], list[str]
        ]
    ] = []
    imports: dict[str, set[str]] = {}
    nfiles = 0
    for f in files:
        lp = leanfiles.local_path(f)
        if not lp.exists():
            continue
        nfiles += 1
        text = lp.read_text(errors="replace")
        lines = text.split("\n")
        code = leanfiles.strip_comments(lines)
        imports[f["path"]] = {
            _lean_path(m.group(1)) for c in code if (m := IMPORT.match(c))
        }
        scopes = _scopes(code)
        stem = Path(f["path"]).stem
        for d in leanfiles.parse(text):
            if d["name"] == "(anonymous)" or not d["name"]:
                continue
            q = d["qname"]
            key = q if q not in by_q else f"{q}@{stem}"
            n = 2
            while key in nodes:
                key = f"{q}@{stem}{n}"
                n += 1
            nodes[key] = {
                "q": q,
                "path": f["path"],
                "line": d["line"],
                "kind": d["kind"],
            }
            by_q.setdefault(q, []).append(key)
            ns, opens = scopes.get(d["_i"], ((), ()))
            raw.append(
                (
                    key,
                    f["path"],
                    d["_i"],
                    d["stop"],
                    code[d["start"] : d["stop"]],
                    ns,
                    opens,
                    [q],
                )
            )
    edges: dict[str, list[str]] = {}
    unresolved: dict[str, list[str]] = {}
    memo: dict[tuple[tuple[str, ...], tuple[str, ...], str], list[str]] = {}

    def lookup(tok: str, ns: tuple[str, ...], opens: tuple[str, ...]) -> list[str]:
        k = (ns, opens, tok)
        if k in memo:
            return memo[k]
        parts = tok.split(".")
        res: list[str] = []
        for cut in range(len(parts), 0, -1):
            t = ".".join(parts[:cut])
            if not t:
                continue
            levels: list[list[str]] = []
            if t.startswith("_root_."):
                levels = [[t[7:]]]
            else:
                levels = [[".".join(ns[:j] + (t,))] for j in range(len(ns), 0, -1)]
                # the root name and the open namespaces share one level: a name found in both is an overload
                last = [t] + [
                    ".".join(ns[:j] + (o, t))
                    for o in opens
                    for j in range(len(ns), -1, -1)
                ]
                levels.append(last)
            for lv in levels:
                hit = [k for c in dict.fromkeys(lv) for k in by_q.get(c, ())]
                if hit:
                    res = hit
                    break
            if res:
                break
        memo[k] = res
        return res

    # dot-notation on locals (`U.foo` with `U : SomeStruct`): `foo` against declared names ending in `.foo`
    by_suffix: dict[str, set[str]] = {}
    for q in by_q:
        parts = q.split(".")
        for j in range(1, len(parts)):
            by_suffix.setdefault(".".join(parts[j:]), set()).add(q)
    # namespaces "in scope" of a file: the parents of the names it and its direct imports declare, and the
    # structures/types themselves (their fields live in `<Type>.field`)
    path_ns: dict[str, set[str]] = {}
    for n in nodes.values():
        s_ = path_ns.setdefault(n["path"], set())
        s_.add(n["q"].rpartition(".")[0])
        if n["kind"] in _TYPE_KINDS:
            s_.add(n["q"])
    file_scope: dict[str, set[str]] = {}

    def scope_of(path: str) -> set[str]:
        if path not in file_scope:
            sc = set(path_ns.get(path, ()))
            for imp in imports.get(path, ()):
                sc |= path_ns.get(imp, set())
            file_scope[path] = sc
        return file_scope[path]

    suffix_edges: dict[str, list[str]] = {}
    suffix_global: dict[str, list[str]] = {}
    ambiguous: dict[str, list[str]] = {}

    def by_local_suffix(
        tok: str, path: str, ns: tuple[str, ...], opens: tuple[str, ...], me: str
    ) -> tuple[list[str], bool, bool]:
        """-> (node keys, ambiguous, global): the token minus its first segment, longest tail first.

        Candidates are declared names `<P>.<tail>` whose namespace P is in scope (declared in this file or a direct
        import, or the enclosing/opened namespace); any tail is allowed then, plain lowercase words included. With
        none in scope, a unique match of a specific tail (snake_case, camelCase, dotted) anywhere is the fallback."""
        parts = tok.split(".")
        scope = set(scope_of(path))
        scope |= {".".join(ns[:j]) for j in range(1, len(ns) + 1)}
        scope |= {".".join(ns[:j] + (o,)) for o in opens for j in range(len(ns) + 1)}
        tails = [".".join(parts[1:cut]) for cut in range(len(parts), 1, -1)]
        if (
            len(parts) > 2
        ):  # `U.state.denominator`: the field's type is unknown, try the last segment alone
            tails.append(parts[-1])
        for tail in tails:
            qs = by_suffix.get(tail)
            if not qs:
                continue
            near = {q for q in qs if q[: -len(tail) - 1] in scope and q != me}
            if near:
                if len(near) > 1:
                    here = {
                        q
                        for q in near
                        if any(nodes[k]["path"] == path for k in by_q[q])
                    }
                    if len(here) == 1:
                        near = here
                    elif len(near) > _MAX_SCOPED:
                        return [], True, False
                return [k for q in sorted(near) for k in by_q[q]], False, False
            if not _SPECIFIC.search(tail):
                continue  # a plain lowercase word (`x.map`, `s.image`) is as likely Mathlib as ours
            if len(qs) > 1:
                return [], True, False
            return list(by_q[next(iter(qs))]), False, True
        return [], False, False

    for key, path, _i, _stop, body, ns, opens, _q in raw:
        deps: set[str] = set()
        unres: set[str] = set()
        sfx: set[str] = set()
        glob: set[str] = set()
        amb: set[str] = set()
        for tok in TOKEN.findall("\n".join(body)):
            tok = tok.rstrip(".")
            if tok in _SKIP or not tok:
                continue
            got = lookup(tok, ns, opens)
            if got:
                if len(got) > 1:
                    same = [g for g in got if nodes[g]["path"] == path]
                    imp = [g for g in got if nodes[g]["path"] in imports.get(path, ())]
                    got = same or imp or got
                deps.update(got)
            else:
                hit, is_amb, is_glob = (
                    by_local_suffix(tok, path, ns, opens, nodes[key]["q"])
                    if "." in tok
                    else ([], False, False)
                )
                if hit:
                    sfx.update(hit)
                    if is_glob:
                        glob.update(hit)
                    deps.update(hit)
                elif "." in tok or "_" in tok:
                    unres.add(tok)
                    if is_amb:
                        amb.add(tok)
        deps.discard(key)
        sfx.discard(key)
        glob.discard(key)
        if sfx:
            suffix_edges[key] = sorted(sfx)
        if glob:
            suffix_global[key] = sorted(glob)
        if amb:
            ambiguous[key] = sorted(amb)
        if deps:
            edges[key] = sorted(deps)
        if unres:
            unresolved[key] = sorted(unres)
    return {
        "version": GRAPH_VERSION,
        "nfiles": nfiles,
        "nodes": nodes,
        "edges": edges,
        "unresolved": unresolved,
        "suffix_edges": suffix_edges,  # the `resolved_by: "suffix"` and "suffix-global" edges (also in `edges`)
        "suffix_global": suffix_global,  # the subset resolved only by a unique global match
        "ambiguous": ambiguous,  # suffix matched several declarations: no edge
    }


def cache_key(files: list[dict[str, Any]]) -> str:
    h = hashlib.sha1(f"v{GRAPH_VERSION}\n".encode())
    for f in sorted(files, key=lambda f: f["path"]):
        if leanfiles.local_path(f).exists():
            h.update(f"{f['path']}\0{f['sha']}\n".encode())
    return h.hexdigest()[:16]


def load_graph(files: list[dict[str, Any]] | None = None) -> Graph:
    files = files if files is not None else leanfiles.load_index()
    key = cache_key(files)
    d = leanfiles.cache_dir()
    p = d / f"deps-{key}.json"
    try:
        return json.loads(p.read_text())
    except (OSError, ValueError):
        pass
    g = build_graph(files)
    d.mkdir(parents=True, exist_ok=True)
    for old in d.glob("deps-*.json"):
        old.unlink(missing_ok=True)
    paths.write_json(p, g)
    return g


# ---------------------------------------------------------------- queries
def select(g: Graph, spec: str, files: list[dict[str, Any]] | None = None) -> set[str]:
    """Spec -> node keys: a declaration name, a file (all its declarations), or a comma list of those."""
    out: set[str] = set()
    for want in [s.strip() for s in spec.split(",") if s.strip()]:
        nodes = g["nodes"]
        ex = [k for k, n in nodes.items() if n["q"] == want or k == want]
        ex = ex or [k for k, n in nodes.items() if n["q"].endswith("." + want)]
        if len({nodes[k]["q"] for k in ex}) > 1:
            raise SystemExit(
                f"lean deps: {want!r} is ambiguous: "
                + ", ".join(sorted({nodes[k]["q"] for k in ex})[:10])
            )
        if ex:
            out.update(ex)
            continue
        try:
            f = leanfiles.resolve(
                want, files if files is not None else leanfiles.load_index()
            )
        except SystemExit:
            raise SystemExit(f"lean deps: no declaration or file {want!r}") from None
        ks = [k for k, n in nodes.items() if n["path"] == f["path"]]
        if not ks:
            raise SystemExit(
                f"lean deps: {f['path']} has no declarations in the graph (not cached? `lean get`)"
            )
        out.update(ks)
    return out


def reverse(g: Graph) -> dict[str, list[str]]:
    r: dict[str, list[str]] = {}
    for s, ds in g["edges"].items():
        for d in ds:
            r.setdefault(d, []).append(s)
    return r


def closure(
    adj: dict[str, list[str]], start: set[str], depth: int | None = None
) -> dict[str, int]:
    """BFS: node -> distance (start nodes at 0)."""
    dist = {s: 0 for s in start}
    q = deque(start)
    while q:
        u = q.popleft()
        if depth is not None and dist[u] >= depth:
            continue
        for v in adj.get(u, ()):
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def compare(g: Graph, a: set[str], b: set[str]) -> dict[str, Any]:
    ca = set(closure(g["edges"], a))
    cb = set(closure(g["edges"], b))
    inter = ca & cb
    union = ca | cb
    return {
        "shared": sorted(inter),
        "a_only": sorted(ca - cb),
        "b_only": sorted(cb - ca),
        "jaccard": len(inter) / len(union) if union else 0.0,
        "a_in_b": len(inter) / len(ca) if ca else 0.0,
        "b_in_a": len(inter) / len(cb) if cb else 0.0,
        "size_a": len(ca),
        "size_b": len(cb),
    }


def export(g: Graph, path: str) -> int:
    n = 0
    with open(path, "w") as fh:
        for s in sorted(g["edges"]):
            sfx = set(g.get("suffix_edges", {}).get(s, ()))
            glob = set(g.get("suffix_global", {}).get(s, ()))
            for d in g["edges"][s]:
                # the node key (`q@File` for a name declared in several files), so such copies keep their own edges
                row = {"src": ID_PREFIX + s, "dst": ID_PREFIX + d}
                if d in glob:
                    row["resolved_by"] = "suffix-global"
                elif d in sfx:
                    row["resolved_by"] = "suffix"
                fh.write(json.dumps(row) + "\n")
                n += 1
    return n


# ---------------------------------------------------------------- command
def _fmt(g: Graph, k: str) -> str:
    n = g["nodes"][k]
    return f"{n['q']}  ({n['kind']}, {Path(n['path']).stem}:{n['line']})"


def _show_levels(g: Graph, dist: dict[str, int], mx: int) -> None:
    by: dict[int, list[str]] = {}
    for k, d in dist.items():
        if d:
            by.setdefault(d, []).append(k)
    shown = 0
    for d in sorted(by):
        print(f"depth {d}: {len(by[d])}")
        for k in sorted(by[d], key=lambda k: g["nodes"][k]["q"]):
            if shown < mx:
                print("  " + _fmt(g, k))
                shown += 1
    total = sum(len(v) for v in by.values())
    if total > shown:
        print(f"  ... ({total - shown} more; --max N)")


def cmd_deps(a: argparse.Namespace) -> None:
    if a.exact or a.vs_text:
        from principia import leanexact

        leanexact.cmd_deps_exact(a)
        return
    files = leanfiles.load_index()
    g = load_graph(files)
    nodes, edges = g["nodes"], g["edges"]
    if a.stats:
        print(
            f"lean deps: {g['nfiles']} cached files, {len(nodes)} declarations, "
            f"{sum(len(v) for v in edges.values())} edges "
            f"({sum(len(v) for v in g.get('suffix_edges', {}).values())} resolved_by suffix, "
            f"{sum(len(v) for v in g.get('suffix_global', {}).values())} of them suffix-global), "
            f"{sum(len(v) for v in g['unresolved'].values())} unresolved refs "
            f"({sum(len(v) for v in g.get('ambiguous', {}).values())} ambiguous suffix)"
        )
        return
    if a.export:
        print(f"{export(g, a.export)} edges -> {a.export}")
        return
    if a.compare:
        sa, sb = select(g, a.compare[0], files), select(g, a.compare[1], files)
        r = compare(g, sa, sb)
        print(
            f"A = {a.compare[0]}: {r['size_a']} decls in its transitive core (itself included)"
        )
        print(f"B = {a.compare[1]}: {r['size_b']}")
        print(
            f"shared {len(r['shared'])}, A only {len(r['a_only'])}, B only {len(r['b_only'])}; jaccard {r['jaccard']:.3f}, "
            f"A in B {r['a_in_b']:.3f}, B in A {r['b_in_a']:.3f}"
        )
        for title, ks in (
            ("shared", r["shared"]),
            ("A only", r["a_only"]),
            ("B only", r["b_only"]),
        ):
            print(f"\n{title} ({len(ks)}):")
            for k in ks[: a.max]:
                print("  " + _fmt(g, k))
            if len(ks) > a.max:
                print(f"  ... ({len(ks) - a.max} more; --max N)")
        return
    if not a.decl:
        raise SystemExit(
            "lean deps: give a declaration (or --compare A B, --export FILE, --stats)"
        )
    start = select(g, a.decl, files)
    adj = reverse(g) if a.rdeps else edges
    dist = closure(adj, start, a.depth)
    what = "users of" if a.rdeps else "dependencies of"
    print(
        f"# {what} {a.decl} ({len(start)} declaration{'s' if len(start) != 1 else ''})"
    )
    if len(start) == 1:
        k = next(iter(start))
        print("  " + _fmt(g, k))
    _show_levels(g, dist, a.max)
    if not a.rdeps and len(start) == 1:
        un = g["unresolved"].get(next(iter(start)))
        if un:
            print(
                f"unresolved (not ledger names, likely Mathlib/core): {', '.join(un[:20])}{' ...' if len(un) > 20 else ''}"
            )


def add_parser(sub: Any) -> None:
    x = sub.add_parser(
        "deps", help="source-level dependency graph of the cached ledger"
    )
    x.add_argument("decl", nargs="?")
    x.add_argument(
        "--depth",
        type=int,
        default=None,
        help="limit the transitive depth (default: all)",
    )
    x.add_argument("--rdeps", action="store_true", help="users instead of dependencies")
    x.add_argument("--compare", nargs=2, metavar=("A", "B"))
    x.add_argument("--export", metavar="FILE.jsonl")
    x.add_argument("--stats", action="store_true")
    x.add_argument("--max", type=int, default=60, help="rows per list")
    x.add_argument(
        "--exact",
        action="store_true",
        help="query the exact graph from `lean exact build` instead of the source-level one",
    )
    x.add_argument(
        "--vs-text",
        action="store_true",
        help="precision/recall of the source-level edges against the exact graph",
    )
    x.set_defaults(fn=cmd_deps)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        prog="principia lean deps",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    s = p.add_subparsers(dest="cmd", required=True)
    add_parser(s)
    a = p.parse_args(["deps"] + (sys.argv[1:] if argv is None else argv))
    a.fn(a)
    return 0
