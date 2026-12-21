"""principia lean exact: exact Lean dependencies of ledger declarations, from a local Lean install (backlog #411).

  lean exact scan <path|stem>...        safety scan of ledger files and their import closure (nothing compiled)
  lean exact sandbox-test               prove the sandbox profile: network and outside writes must fail
  lean exact build <path|stem>... [--max-files N]   scan, copy, compile (sandboxed, one at a time) and extract
  lean exact show                       what the exact graph cache holds

The graph lands in the lean cache dir as deps-exact.json; `lean deps --exact ...` queries it and
`lean deps --exact --vs-text` compares it with the source-level graph.

Safety (user conditions, 21 Dec). Ledger files are other people's code:
  * every file is scanned first; a file with any construct that can run code at elaboration time (`#eval`, `run_cmd`,
    `initialize`, `unsafe`, `@[extern]`, `implemented_by`, `native_decide`, `IO.`, `System.`, new syntax, elaborators,
    macros, notation, ...) is skipped, and so is a file importing anything outside Mathlib.*, Collatz.*, Challenge, or
    (transitively) a skipped file;
  * only .lean sources are copied, into our own project (~/lean/collatz-local/ledger/src); no lakefile is run;
  * `lean` runs under `sandbox-exec` with no network and writes only into ledger/build;
  * one compile at a time; each is logged to ~/lean/usage.log (secs, peak MB) like ~/lean/check.sh.
The extractor is our own Lean file (`Expr.getUsedConstants` on type and value of every constant of the target
modules), run in the same sandbox.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from principia import leanfiles

LEAN_HOME = Path(os.path.expanduser("~/lean"))
PROJECT = LEAN_HOME / "collatz-local"
TOOLCHAIN = Path(os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0"))
USAGE_LOG = LEAN_HOME / "usage.log"
CACHE_NAME = "deps-exact.json"
BACKOFF = (
    60,
    180,
    600,
)  # seconds between fetch retries (platform DB overloaded at times)

# ---------------------------------------------------------------- scanner
# Words that can run code at elaboration time, or define new syntax / elaborators. Matched on code with comments and
# string/char literals blanked out, as whole tokens.
FORBIDDEN_WORDS = (
    "run_cmd",
    "run_elab",
    "run_meta",
    "run_tac",
    "initialize",
    "builtin_initialize",
    "unsafe",
    "implemented_by",
    "native_decide",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "binder_predicate",
    "meta",
    "extern",
    "export",
    "init",
    "builtin_init",
    "command_elab",
    "term_elab",
    "tactic_elab",
    "csimp",
    "decide!",
    "ofReduceBool",
    "Lean.ofReduceBool",
    "MetaM",
    "TacticM",
    "TermElabM",
    "CommandElabM",
    "CoreM",
    "MacroM",
    "IO",
    "EIO",
    "BaseIO",
    "Lean.Elab",
    "Lean.Meta",
    "Lean.Parser",
)
FORBIDDEN_PREFIXES = (
    "IO.",
    "System.",
    "Lean.Elab.",
    "Lean.Meta.",
    "Lean.Parser.",
    "Lean.Environment",
)
ALLOWED_HASH = {
    "check",
    "print",
    "reduce",
    "synth",
    "help",
    "lint",
}  # `#` commands that only read
TOKEN = re.compile(r"#?[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*!?")
IMPORT = re.compile(r"^\s*import\s+(.+?)\s*$")


def blank_code(text: str) -> str:
    """The text with comments (nested block, line, docstrings) and string/char literals replaced by spaces.
    Newlines are kept so positions stay meaningful."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            out.append("".join("\n" if ch == "\n" else " " for ch in text[i:j]))
            i = j
        elif c == "'" and (
            i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?.")
        ):
            # a char literal 'x' or '\n' (a prime after an identifier, h', is not one)
            m = re.match(r"'(?:\\.[^']{0,8}|[^'\\\n])'", text[i:])
            if m:
                out.append(" " * len(m.group(0)))
                i += len(m.group(0))
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def imports_of(text: str) -> list[str]:
    mods: list[str] = []
    for ln in blank_code(text).split("\n"):
        m = IMPORT.match(ln)
        if m:
            mods += m.group(1).split()
    return mods


def import_allowed(mod: str) -> bool:
    return (
        mod == "Challenge"
        or mod == "Mathlib"
        or mod.startswith(("Mathlib.", "Collatz."))
    )


def scan(text: str) -> list[str]:
    """Reasons to refuse compiling this file (empty list: OK). Conservative: a false skip is fine, a miss is not."""
    reasons: list[str] = []
    code = blank_code(text)
    for mod in imports_of(text):
        if not import_allowed(mod):
            reasons.append(f"import {mod}")
    if "«" in code or "»" in code:
        reasons.append(
            "guillemet identifier"
        )  # «...» can spell any name past the token check
    seen: set[str] = set()
    for m in TOKEN.finditer(code):
        tok = m.group(0)
        if tok.startswith("#"):
            name = tok[1:]
            if name not in ALLOWED_HASH and tok not in seen:
                seen.add(tok)
                reasons.append(tok)
            continue
        hit = tok if tok in FORBIDDEN_WORDS else None
        if hit is None:
            hit = next((p for p in FORBIDDEN_PREFIXES if tok.startswith(p)), None)
        if hit is None:
            # dotted access to a forbidden root, e.g. `Foo.unsafe` is fine, but `IO` as any segment start is not
            first = tok.split(".")[0]
            hit = first if first in ("IO", "System", "EIO", "BaseIO") else None
        if hit and hit not in seen:
            seen.add(hit)
            reasons.append(hit)
    return reasons


# ---------------------------------------------------------------- import closure
def module_path(mod: str) -> str:
    return mod.replace(".", "/") + ".lean"


def _fetch_gently(f: dict[str, Any]) -> Path:
    last: BaseException | None = None
    for wait in (0, *BACKOFF):
        if wait:
            print(
                f"lean exact: fetch failed ({last}); retrying in {wait}s",
                file=sys.stderr,
            )
            time.sleep(wait)
        try:
            return leanfiles.fetch(f)
        except (OSError, SystemExit) as e:
            last = e
    raise SystemExit(f"lean exact: could not fetch {f['path']}: {last}")


def _find(mod: str, by_path: dict[str, dict[str, Any]]) -> dict[str, Any] | None:
    p = module_path(mod)
    if p in by_path:
        return by_path[p]
    stem = p.rsplit("/", 1)[-1]
    for root in leanfiles.LEDGER_ROOTS:
        c = f"{root}/{stem}"
        if c in by_path and module_path(mod).startswith("Collatz/"):
            return by_path[c]
    return None


def closure(
    targets: list[str], files: list[dict[str, Any]], fetch: bool = True
) -> dict[str, Any]:
    """Walk imports from the target modules. -> {order: [mod...] (dependencies first), skipped: {mod: [reasons]},
    texts: {mod: text}, external: [Mathlib-side imports]}. A module is skipped for its own scan, an unknown import, or
    a skipped import."""
    by_path = {f["path"]: f for f in files}
    texts: dict[str, str] = {}
    own: dict[str, list[str]] = {}
    deps: dict[str, list[str]] = {}
    external: set[str] = set()
    stack = list(targets)
    while stack:
        mod = stack.pop()
        if mod in own:
            continue
        f = _find(mod, by_path)
        if f is None:
            own[mod] = ["not in the ledger index"]
            deps[mod] = []
            continue
        lp = leanfiles.local_path(f)
        if not lp.exists():
            if not fetch:
                own[mod] = ["not cached"]
                deps[mod] = []
                continue
            lp = _fetch_gently(f)
            time.sleep(leanfiles.PACE)
        text = lp.read_text(errors="replace")
        texts[mod] = text
        own[mod] = scan(text)
        ims = imports_of(text)
        deps[mod] = [m for m in ims if m.startswith("Collatz.") or m == "Challenge"]
        external |= {m for m in ims if m == "Mathlib" or m.startswith("Mathlib.")}
        stack += [m for m in deps[mod] if m not in own]
    order: list[str] = []
    skipped: dict[str, list[str]] = {}
    state: dict[str, int] = {}

    def visit(m: str) -> bool:  # -> ok
        if state.get(m) == 2:
            return m not in skipped
        if state.get(m) == 1:
            skipped[m] = ["import cycle"]
            return False
        state[m] = 1
        bad = [d for d in deps[m] if not visit(d)]
        state[m] = 2
        if own[m] or bad:
            skipped[m] = own[m] + [f"imports skipped {d}" for d in bad]
            return False
        order.append(m)
        return True

    for t in targets:
        visit(t)
    return {
        "order": order,
        "skipped": skipped,
        "texts": texts,
        "external": sorted(external),
    }


# ---------------------------------------------------------------- sandbox
def ledger_dirs(project: Path = PROJECT) -> tuple[Path, Path]:
    return project / "ledger" / "src", project / "ledger" / "build"


def _sb_str(p: Path | str) -> str:
    return '"' + str(p).replace("\\", "\\\\").replace('"', '\\"') + '"'


def sandbox_profile(write_dir: Path) -> str:
    """No network at all; file writes only under write_dir (realpath: /tmp is /private/tmp on macOS) and /dev/null."""
    w = os.path.realpath(write_dir)
    return "\n".join(
        [
            "(version 1)",
            "(allow default)",
            "(deny network*)",
            "(deny file-write*)",
            f"(allow file-write* (subpath {_sb_str(w)}))",
            '(allow file-write-data (literal "/dev/null"))',
        ]
    )


def sandboxed(cmd: list[str], write_dir: Path) -> list[str]:
    return ["/usr/bin/sandbox-exec", "-p", sandbox_profile(write_dir), *cmd]


def lean_bin() -> Path:
    return TOOLCHAIN / "bin" / "lean"


def lean_path(build: Path, project: Path = PROJECT) -> str:
    """LEAN_PATH without running lake: our build dir, each package's build lib, the toolchain lib."""
    parts = [str(build)]
    pk = project / ".lake" / "packages"
    if pk.is_dir():
        parts += sorted(
            str(d / ".lake" / "build" / "lib" / "lean")
            for d in pk.iterdir()
            if d.is_dir()
        )
    parts.append(str(TOOLCHAIN / "lib" / "lean"))
    return ":".join(parts)


def run_lean(
    args: list[str], build: Path, label: str, timeout: int = 3600, sandbox: bool = True
) -> tuple[int, str, int, int]:
    """Run `lean args` sandboxed (writes only under build), logged to ~/lean/usage.log. -> (rc, output, secs, peak_mb)."""
    build.mkdir(parents=True, exist_ok=True)
    env = {
        "PATH": "/usr/bin:/bin",
        "HOME": str(build),
        "LEAN_PATH": lean_path(build),
        "TMPDIR": str(build),
    }
    cmd = ["/usr/bin/time", "-l", str(lean_bin()), *args]
    if sandbox:
        cmd = sandboxed(cmd, build)
    else:  # only for the self-test's control run of our own probe
        label += " (no sandbox, control)"
    t0 = time.time()
    try:
        p = subprocess.run(
            cmd, env=env, capture_output=True, text=True, timeout=timeout
        )
        rc, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        rc, out, err = 124, str(e.stdout or ""), str(e.stderr or "")
    secs = int(time.time() - t0)
    m = re.search(r"(\d+)\s+maximum resident set size", err)
    peak = int(m.group(1)) // 1048576 if m else -1
    err = "\n".join(
        ln
        for ln in err.split("\n")
        if not re.match(r"\s*\d+\s+[a-z]", ln) and "real" not in ln
    )
    now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
    try:
        with USAGE_LOG.open("a") as fh:
            fh.write(
                f"{now} run {label} rc={rc} secs={secs} peak_mb={peak} sandbox={int(sandbox)}\n"
            )
    except OSError:
        pass
    return rc, out + err, secs, peak


# ---------------------------------------------------------------- compile + extract
def stage(order: list[str], texts: dict[str, str], src: Path) -> None:
    """Copy the .lean sources (text only) into our project under their module paths."""
    for m in order:
        p = src / module_path(m)
        p.parent.mkdir(parents=True, exist_ok=True)
        if not p.exists() or p.read_text() != texts[m]:
            p.write_text(texts[m])


def compile_module(mod: str, src: Path, build: Path) -> tuple[int, str, int, int]:
    rel = module_path(mod)
    olean = build / rel.replace(".lean", ".olean")
    ilean = build / rel.replace(".lean", ".ilean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    srcf = src / rel
    if olean.exists() and olean.stat().st_mtime > srcf.stat().st_mtime:
        return 0, "up to date", 0, 0
    # the source must be readable under the sandbox (reads are allowed); outputs go to build
    return run_lean(
        [f"--root={src}", "-o", str(olean), "-i", str(ilean), str(srcf)],
        build,
        Path(rel).name,
    )


EXTRACT = """import Lean
import {imports}
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let isOurs (m : Name) : Bool := (`Collatz).isPrefixOf m || m == `Challenge
  for i in [0:mods.size] do
    let m := mods[i]!
    if !(isOurs m) then continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec" | .quotInfo _ => "quot"
      let used := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstants | none => #[])
      let mut ours : Array String := #[]
      let mut other : Nat := 0
      for c in used.toList.eraseDups do
        match env.getModuleIdxFor? c with
        | some j => if isOurs mods[j.toNat]! then ours := ours.push c.toString else other := other + 1
        | none => pure ()
      IO.println ("D\\t" ++ n.toString ++ "\\t" ++ m.toString ++ "\\t" ++ kind ++ "\\t" ++
        (if ((privateToUserName? n).getD n).isInternalDetail then "1" else "0") ++ "\\t" ++ toString other ++ "\\t" ++ " ".intercalate ours.toList)
"""


def extractor_source(modules: list[str]) -> str:
    return EXTRACT.replace("{imports}", "\nimport ".join(modules))


def parse_extract(out: str) -> dict[str, dict[str, Any]]:
    raw: dict[str, dict[str, Any]] = {}
    for ln in out.split("\n"):
        if not ln.startswith("D\t"):
            continue
        parts = ln.split("\t")
        if len(parts) < 7:
            continue
        _, n, mod, kind, internal, other, ours = parts[:7]
        raw[n] = {
            "module": mod,
            "kind": kind,
            "internal": internal == "1",
            "mathlib": int(other),
            "uses": ours.split() if ours else [],
        }
    return raw


PRIVATE = re.compile(r"^_private\.[\w.']+?\.0\.")


def user_name(n: str) -> str:
    return PRIVATE.sub("", n)


def fold(raw: dict[str, dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Public view: internal constants (match_, proof_, eq_ lemmas, ...) are inlined into their users; private names
    are shown as written. -> {name: {module, kind, mathlib, uses: [names]}}."""

    def expand(n: str, seen: set[str]) -> set[str]:
        out: set[str] = set()
        for u in raw.get(n, {}).get("uses", []):
            if u in seen:
                continue
            seen.add(u)
            if raw.get(u, {}).get("internal"):
                out |= expand(u, seen)
            else:
                out.add(user_name(u))
        return out

    g: dict[str, dict[str, Any]] = {}
    for n, d in raw.items():
        if d["internal"]:
            continue
        un = user_name(n)
        uses = sorted(expand(n, {n}) - {un})
        g[un] = {
            "module": d["module"],
            "kind": d["kind"],
            "mathlib": d["mathlib"],
            "uses": uses,
        }
    return g


def extract(compiled: list[str], bdir: Path) -> tuple[dict[str, dict[str, Any]], int]:
    """Run our extractor over the compiled modules (sandboxed). -> (folded graph, peak MB)."""
    ex = bdir / "Extract.lean"
    ex.write_text(extractor_source(compiled))
    rc, out, secs, pk = run_lean([f"--root={bdir}", str(ex)], bdir, "Extract.lean")
    print(f"lean exact: extract rc={rc} {secs}s peak {pk} MB", flush=True)
    if rc:
        raise SystemExit("lean exact: extractor failed:\n" + out[-2000:])
    return fold(parse_extract(out)), pk


def cache_path() -> Path:
    return leanfiles.cache_dir() / CACHE_NAME


def load_exact() -> dict[str, Any]:
    try:
        return json.loads(cache_path().read_text())
    except (OSError, ValueError):
        raise SystemExit(
            "lean exact: no exact graph yet; run `./p lean exact build <targets>` (heavy: run it via ./p jobs run)"
        ) from None


def build(targets: list[str], max_files: int | None = None) -> dict[str, Any]:
    files = leanfiles.load_index()
    mods = [_module_of(t, files) for t in targets]
    cl = closure(mods, files)
    src, bdir = ledger_dirs()
    order = cl["order"][:max_files] if max_files else cl["order"]
    stage(order, cl["texts"], src)
    compiled: list[str] = []
    failed: dict[str, str] = {}
    peak = 0
    for m in order:
        if any(d in failed for d in _deps_of(cl["texts"][m])):
            failed[m] = "a dependency failed"
            continue
        rc, out, secs, pk = compile_module(m, src, bdir)
        peak = max(peak, pk)
        print(f"lean exact: {m} rc={rc} {secs}s peak {pk} MB", flush=True)
        if rc:
            failed[m] = out.strip()[-600:]
        else:
            compiled.append(m)
    graph: dict[str, Any] = {}
    if compiled:
        graph, pk = extract(compiled, bdir)
        peak = max(peak, pk)
    res = {
        "targets": mods,
        "compiled": compiled,
        "failed": failed,
        "skipped": cl["skipped"],
        "peak_mb": peak,
        "lean": "v4.36.0",
        "built_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "nodes": graph,
    }
    p = cache_path()
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(res, indent=1, sort_keys=True))
    return res


def _deps_of(text: str) -> list[str]:
    return [m for m in imports_of(text) if m.startswith("Collatz.") or m == "Challenge"]


def _module_of(name: str, files: list[dict[str, Any]]) -> str:
    if re.fullmatch(r"[\w.]+", name) and "." in name and not name.endswith(".lean"):
        return name
    f = leanfiles.resolve(name, files)
    return f["path"].removesuffix(".lean").replace("/", ".")


# ---------------------------------------------------------------- comparison with the text graph
def compare_text(exact: dict[str, Any], text_graph: dict[str, Any]) -> dict[str, Any]:
    """Precision/recall of the source-level edges against the exact ones, on the compiled modules.
    Exact names map to the longest dotted prefix that is a text-graph declaration (Foo.mk -> Foo); edges are kept when
    both ends map, src != dst. Text keys `q@File` are reduced to q."""
    tnodes = text_graph["nodes"]
    qs = {v["q"] for v in tnodes.values()}
    compiled_paths = {module_path(m) for m in exact["compiled"]}

    def norm(n: str) -> str | None:
        parts = n.split(".")
        for k in range(len(parts), 0, -1):
            c = ".".join(parts[:k])
            if c in qs:
                return c
        return None

    ex_edges: set[tuple[str, str]] = set()
    unmapped = 0
    for n, d in exact["nodes"].items():
        s = norm(n)
        if s is None:
            unmapped += 1
            continue
        for u in d["uses"]:
            t = norm(u)
            if t and t != s:
                ex_edges.add((s, t))
    tx_edges: set[tuple[str, str]] = set()
    for k, dsts in text_graph["edges"].items():
        if k not in tnodes or tnodes[k]["path"] not in compiled_paths:
            continue
        s = tnodes[k]["q"]
        for dk in dsts:
            if dk in tnodes and tnodes[dk]["q"] != s:
                tx_edges.add((s, tnodes[dk]["q"]))
    ex_src = {s for s, _ in ex_edges} | {norm(n) for n in exact["nodes"]} - {None}
    tx_edges = {e for e in tx_edges if e[0] in ex_src}
    both = ex_edges & tx_edges
    return {
        "exact_edges": len(ex_edges),
        "text_edges": len(tx_edges),
        "shared": len(both),
        "precision": len(both) / len(tx_edges) if tx_edges else 1.0,
        "recall": len(both) / len(ex_edges) if ex_edges else 1.0,
        "text_only": sorted(tx_edges - ex_edges),
        "exact_only": sorted(ex_edges - tx_edges),
        "unmapped_exact_nodes": unmapped,
    }


def reach(nodes: dict[str, dict[str, Any]], start: set[str]) -> set[str]:
    seen, stack = set(start), list(start)
    while stack:
        for u in nodes.get(stack.pop(), {}).get("uses", []):
            if u in nodes and u not in seen:
                seen.add(u)
                stack.append(u)
    return seen


def module_decls(nodes: dict[str, dict[str, Any]], mod: str) -> set[str]:
    return {n for n, d in nodes.items() if d["module"] == mod}


# ---------------------------------------------------------------- sandbox self-test
PROBE = """def main : IO Unit := pure ()
#eval show IO Unit from do
  try
    IO.FS.writeFile {outside} "x"
    IO.println "WRITE_OUTSIDE ok"
  catch e => IO.println s!"WRITE_OUTSIDE denied {{e}}"
  try
    IO.FS.writeFile {inside} "x"
    IO.println "WRITE_INSIDE ok"
  catch e => IO.println s!"WRITE_INSIDE denied {{e}}"
  try
    let out ← IO.Process.output {{ cmd := "/usr/bin/curl", args := #["-s", "-m", "3", "-o", "/dev/null", "-w", "%{{http_code}}", {url}] }}
    IO.println s!"NET exit={{out.exitCode}} code={{out.stdout}}"
  catch e => IO.println s!"NET denied {{e}}"
"""


def probe_source(outside: Path, inside: Path, url: str) -> str:
    return PROBE.format(
        outside=json.dumps(str(outside)),
        inside=json.dumps(str(inside)),
        url=json.dumps(url),
    )


def sandbox_selftest(
    build: Path, outside_dir: Path, url: str, sandbox: bool = True
) -> dict[str, str]:
    """Our own Lean probe tries a write outside `build`, a write inside, and a network call (curl) under the sandbox.
    -> {"write_outside": ..., "write_inside": ..., "net": ...} (the probe's lines)."""
    build.mkdir(parents=True, exist_ok=True)
    probe = build / "SandboxProbe.lean"
    outside = outside_dir / "sandbox_probe_outside.txt"
    probe.write_text(probe_source(outside, build / "inside.txt", url))
    rc, out, _, _ = run_lean(
        [f"--root={build}", str(probe)],
        build,
        "SandboxProbe.lean",
        timeout=120,
        sandbox=sandbox,
    )
    res = {"rc": str(rc)}
    for ln in out.split("\n"):
        for key in ("WRITE_OUTSIDE", "WRITE_INSIDE", "NET"):
            if ln.startswith(key + " "):
                res[key.lower()] = ln[len(key) + 1 :]
    res["outside_exists"] = str(outside.exists())
    return res


# ---------------------------------------------------------------- CLI
def cmd_exact(a: argparse.Namespace) -> None:
    if a.action == "scan":
        files = leanfiles.load_index()
        cl = closure(
            [_module_of(t, files) for t in a.targets], files, fetch=not a.no_fetch
        )
        print(f"ok ({len(cl['order'])}, dependencies first):")
        for m in cl["order"]:
            print("  " + m)
        print(f"skipped ({len(cl['skipped'])}):")
        for m, r in sorted(cl["skipped"].items()):
            print(f"  {m}: {', '.join(r[:6])}")
        return
    if a.action == "sandbox-test":
        import http.server
        import tempfile
        import threading

        class Quiet(http.server.SimpleHTTPRequestHandler):
            def log_message(self, format: str, *args: Any) -> None:
                pass

        srv = http.server.HTTPServer(("127.0.0.1", 0), Quiet)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{srv.server_port}/"
        with tempfile.TemporaryDirectory() as td:
            res = {"sandboxed": sandbox_selftest(Path(td) / "build", Path(td), url)}
        with tempfile.TemporaryDirectory() as td:
            res["control"] = sandbox_selftest(
                Path(td) / "build", Path(td), url, sandbox=False
            )
        srv.shutdown()
        srv.server_close()
        print(json.dumps(res, indent=1))
        return
    if a.action == "build":
        r = build(a.targets, a.max_files)
        print(
            f"lean exact: {len(r['compiled'])} compiled, {len(r['failed'])} failed, {len(r['skipped'])} skipped, "
            f"{len(r['nodes'])} declarations, peak {r['peak_mb']} MB -> {cache_path()}"
        )
        return
    r = load_exact()
    print(
        f"lean exact: built {r['built_at']}, targets {', '.join(r['targets'])}; {len(r['compiled'])} compiled, "
        f"{len(r['failed'])} failed, {len(r['skipped'])} skipped; {len(r['nodes'])} declarations; peak {r['peak_mb']} MB"
    )
    for m, why in sorted(r["skipped"].items()):
        print(f"  skipped {m}: {', '.join(why[:6])}")
    for m, why in sorted(r["failed"].items()):
        print(f"  failed {m}: {why.splitlines()[-1] if why else ''}")


def add_parser(sub: Any) -> None:
    x = sub.add_parser(
        "exact", help="exact dependencies from a local, sandboxed Lean build (#411)"
    )
    x.add_argument("action", choices=["scan", "sandbox-test", "build", "show"])
    x.add_argument("targets", nargs="*")
    x.add_argument("--max-files", type=int, default=None)
    x.add_argument(
        "--no-fetch", action="store_true", help="scan: do not download missing imports"
    )
    x.set_defaults(fn=cmd_exact)


# ---------------------------------------------------------------- `lean deps --exact` queries
def select_exact(nodes: dict[str, dict[str, Any]], spec: str) -> set[str]:
    """A module (Collatz.X.Y), a file stem (all its declarations), a declaration (qualified or unique suffix), or a
    comma-separated list of those."""
    out: set[str] = set()
    mods = {d["module"] for d in nodes.values()}
    for part in (p.strip() for p in spec.split(",") if p.strip()):
        stem_mods = [m for m in mods if m == part or m.endswith("." + part)]
        if len(stem_mods) == 1:
            out |= module_decls(nodes, stem_mods[0])
        elif part in nodes:
            out.add(part)
        else:
            hits = [n for n in nodes if n.endswith("." + part)]
            if len(hits) != 1:
                raise SystemExit(
                    f"lean deps --exact: {part!r} matches {len(hits)} declarations"
                    + (
                        ": " + ", ".join(sorted(hits)[:10])
                        if hits
                        else " (not in the exact graph)"
                    )
                )
            out.add(hits[0])
    return out


def cmd_deps_exact(a: argparse.Namespace) -> None:
    r = load_exact()
    nodes: dict[str, dict[str, Any]] = r["nodes"]
    print(
        f"# exact graph (Lean {r['lean']}, built {r['built_at']}): {len(r['compiled'])} modules, {len(nodes)} declarations"
    )
    if a.vs_text:
        from principia import leandeps

        c = compare_text(r, leandeps.load_graph())
        print(
            f"text-level edges vs exact on the compiled files: precision {c['precision']:.3f} "
            f"({c['shared']}/{c['text_edges']} text edges are real), recall {c['recall']:.3f} "
            f"({c['shared']}/{c['exact_edges']} exact edges found); {c['unmapped_exact_nodes']} exact declarations "
            "have no text-level node (auto-generated or unparsed)"
        )
        for title, es in (
            ("text only (false edges)", c["text_only"]),
            ("exact only (missed)", c["exact_only"]),
        ):
            print(f"\n{title} ({len(es)}):")
            for s, t in es[: a.max]:
                print(f"  {s} -> {t}")
        return
    if a.compare:
        sa, sb = select_exact(nodes, a.compare[0]), select_exact(nodes, a.compare[1])
        ra, rb = reach(nodes, sa), reach(nodes, sb)
        shared = sorted(ra & rb)
        print(
            f"A = {a.compare[0]}: {len(ra)} in its transitive core; B = {a.compare[1]}: {len(rb)}"
        )
        print(
            f"shared {len(shared)}, jaccard {len(shared) / max(1, len(ra | rb)):.3f}; Mathlib constants used directly: "
            f"A {sum(nodes[n]['mathlib'] for n in sa)}, B {sum(nodes[n]['mathlib'] for n in sb)}"
        )
        for n in shared[: a.max]:
            print(f"  {n}  ({nodes[n]['kind']}, {nodes[n]['module']})")
        return
    if a.stats or not a.decl:
        print(
            f"{sum(len(d['uses']) for d in nodes.values())} edges; skipped modules {len(r['skipped'])}"
        )
        return
    start = select_exact(nodes, a.decl)
    if a.rdeps:
        users = {n for n, d in nodes.items() if set(d["uses"]) & start}
        print(f"direct users of {a.decl}: {len(users)}")
        for n in sorted(users)[: a.max]:
            print("  " + n)
        return
    for n in sorted(start)[: a.max]:
        d = nodes[n]
        print(
            f"{n}  ({d['kind']}, {d['module']}; {d['mathlib']} Mathlib/core constants)"
        )
        for u in d["uses"]:
            print("  -> " + u)
