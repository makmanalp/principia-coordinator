"""principia lean exact check <file.lean>: check one of OUR files against the locally compiled ledger (#411).

The ledger oleans were built from other people's code, so they are only ever loaded under the same deny-by-default
sandbox the ledger was built in (leanexact.sandbox_profile). Here the ledger build dir and the packages are read-only:
the only writable place is a fresh temp dir for the run. No lake, no lakefile. The server check stays the verdict.
"""

from __future__ import annotations

import re
import shutil
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from principia import leanexact as X

DEFAULT_TIMEOUT = 600
DEFAULT_LINES = 60
UNPROVED = re.compile(r"(?<![\w'.])(sorry|sorryAx|admit|axiom)(?![\w'])")


@dataclass
class Imports:
    """The ledger modules the file imports, directly or not, as the local build has them."""

    total: int = 0
    missing: dict[str, str] = field(default_factory=dict)  # module -> why
    stubbed: list[str] = field(default_factory=list)  # proofs replaced by local sorry
    sorries: list[str] = field(default_factory=list)  # source has sorry/axiom anyway
    stale: list[str] = field(default_factory=list)  # olean older than the staged source


def _why_missing(mod: str, src: Path, cache: dict[str, Any]) -> str:
    skipped = cache.get("skipped", {}).get(mod)
    if skipped:
        return "excluded or skipped: " + "; ".join(skipped[:3])
    failed = cache.get("failed", {}).get(mod)
    if failed:
        return "failed to compile: " + failed.strip().splitlines()[-1][:160]
    if not (src / X.module_path(mod)).is_file():
        return "not staged in the local build"
    return "staged but not compiled"


def unproved_uses(text: str) -> list[tuple[int, str]]:
    """(line, word) for each sorry/sorryAx/admit/axiom outside comments and strings."""
    code = X.blank_code(text)
    return [
        (code.count("\n", 0, m.start()) + 1, m.group(1))
        for m in UNPROVED.finditer(code)
    ]


def check_imports(text: str, src: Path, build: Path, cache: dict[str, Any]) -> Imports:
    res = Imports()
    records = cache.get("modules", {})
    seen: set[str] = set()
    stack = [m for m in X.imports_of(text) if X.is_ledger(m)]
    tainted: list[str] = []  # recorded as depending on a stub
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        source = src / X.module_path(mod)
        body = source.read_text(errors="replace") if source.is_file() else None
        if body is not None:
            stack += [m for m in X.imports_of(body) if X.is_ledger(m)]
        olean = build / X.module_path(mod).replace(".lean", ".olean")
        if not olean.is_file():
            res.missing[mod] = _why_missing(mod, src, cache)
            continue
        rec = records.get(mod, {})
        if rec.get("stubbed"):
            res.stubbed.append(mod)
        elif body is not None and unproved_uses(body):
            res.sorries.append(mod)
        if rec.get("depends_on_stub"):
            tainted.append(mod)
        hf = olean.with_suffix(".srchash")
        if body is not None and hf.is_file():
            if hf.read_text().strip() != X.source_hash(source.read_bytes()):
                res.stale.append(mod)
    if tainted and not res.stubbed:  # the stubbed module itself has no record
        res.stubbed = tainted
    res.total = len(seen)
    for names in (res.stubbed, res.sorries, res.stale):
        names.sort()
    return res


def _some(names: list[str], n: int = 6) -> str:
    short = [m.rsplit(".", 1)[-1] for m in names[:n]]
    return ", ".join(short) + (f", +{len(names) - n} more" if len(names) > n else "")


def verdict(rc: int, imports: Imports, own_unproved: bool) -> str:
    if rc == X.TIMEOUT_RC:
        return "TIMEOUT"
    if rc == X.MEMCAP_RC:
        return "MEMCAP"
    if rc:
        return "FAIL"
    notes: list[str] = []
    if imports.stubbed:
        notes.append(f"depends on local stubs: {_some(imports.stubbed)}")
    if imports.sorries:
        notes.append(f"depends on sorry/axiom in: {_some(imports.sorries)}")
    if own_unproved:
        notes.append("this file uses sorry/axiom")
    return f"PASS ({'; '.join(notes)})" if notes else "PASS"


def trim(out: str, limit: int) -> str:
    lines = out.rstrip().split("\n")
    if len(lines) > limit:
        lines = lines[:limit] + [f"... ({len(lines) - limit} more lines)"]
    return "\n".join(lines)


def report_lines(text: str, imports: Imports) -> list[str]:
    """What is printed before Lean runs: scan warnings, sorry/axiom uses, the state of the imports."""
    out = [f"warning (scan, not a refusal): {r}" for r in X.scan(text)]
    out += [f"warning: line {n}: {w}" for n, w in unproved_uses(text)]
    out.append(f"ledger imports (transitive): {imports.total}")
    out += [f"MISSING {m}: {why}" for m, why in sorted(imports.missing.items())]
    if imports.stubbed:
        out.append(
            f"!! LOCAL STUBS (proofs replaced by sorry): {', '.join(imports.stubbed)}"
        )
    if imports.sorries:
        out.append(f"!! imports with sorry/axiom: {', '.join(imports.sorries)}")
    if imports.stale:
        out.append(
            f"warning: olean older than the staged source: {', '.join(imports.stale)}"
        )
    return out


def check(
    file: Path,
    timeout: int = DEFAULT_TIMEOUT,
    max_footprint_gb: float = X.DEFAULT_MAX_FOOTPRINT_GB,
    lines: int = DEFAULT_LINES,
    project: Path = X.PROJECT,
) -> int:
    """-> 0 when Lean accepts the file (possibly PASS with caveats), else 1."""
    if not file.is_file() or file.suffix != ".lean":
        raise SystemExit(f"lean exact check: not a .lean file: {file}")
    if not X.lean_bin().exists():
        raise SystemExit(f"lean exact check: no local Lean at {X.lean_bin()}")
    src, build = X.ledger_dirs(project)
    if not build.is_dir():
        raise SystemExit(f"lean exact check: no local ledger build at {build}")
    text = file.read_text(errors="replace")
    imports = check_imports(text, src, build, X.read_cache())
    for line in report_lines(text, imports):
        print(line)
    sys.stdout.flush()
    if imports.missing:
        print(f"FAIL 0s: {len(imports.missing)} imports are not in the local build")
        return 1
    cap_mb = int(max_footprint_gb * 1024)
    work = Path(tempfile.mkdtemp(prefix="lean-check-")).resolve()
    try:
        copy = work / file.name
        shutil.copyfile(file, copy)
        limit = [f"--memory={cap_mb + X.SHARED_ALLOWANCE_MB}"] if cap_mb else []
        rc, out, secs, peak, foot = X.run_lean_full(
            [*limit, f"--root={work}", str(copy)],
            build,
            f"check {file.name}",
            timeout=timeout,
            cap_mb=cap_mb,
            work=work,
        )
    finally:
        shutil.rmtree(work, ignore_errors=True)
    head = verdict(rc, imports, bool(unproved_uses(text)))
    print(f"{head} {secs}s peak {peak} MB (footprint {foot} MB)")
    body = out.replace(str(copy), str(file)).strip()
    if body:
        print(trim(body, lines))
    return 0 if rc == 0 else 1
