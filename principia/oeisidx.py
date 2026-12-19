"""OEIS sequences about Collatz / 3x+1 as indexed records (the live `oeis` source only answers queries; this one stores entries).

Polls the OEIS JSON search API (https://oeis.org/search?q=...&fmt=json, 1 s apart, generic User-Agent): a fixed list of
sequences by id (SEEDS, A396960 first) and the words "collatz" and "3x+1" in any field, paged 10 at a time. New A-numbers are
the nightly signal (`describe`). Entries go to one JSON file in the local lit cache.

Cloudflare: oeis.org answers automated clients with a "Just a moment..." challenge (HTTP 403, 19 Dec 2026). That is a refusal and is
not routed around: `sync` raises OeisBlocked and keeps the old store. A person can save the JSON of a search in a browser and load it
with `python -m principia.oeisidx import FILE` (same entry format), which then feeds the same records.

Licence: OEIS text is CC BY-SA 4.0. docs/DATASET.md has no share-alike policy, so every record is `local_only` (never exported).
"""

import json
import os
import re
import time
import urllib.error
import urllib.parse
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

BASE = "https://oeis.org"
LABEL = "OEIS (CC BY-SA 4.0), oeis.org"
SEEDS = ("A396960", "A006577", "A006370", "A005186", "A008908", "A070165")
QUERIES = ("collatz", "3x+1")
PAGE = 10
MAX_PAGES = 12  # per query: 120 entries
TERMS = 20

GetRaw = Callable[[str], bytes]


class OeisBlocked(RuntimeError):
    """oeis.org refused the request (Cloudflare challenge or HTTP 403). Report it; do not work around it."""


def _lit() -> Any:
    from principia import lit

    return lit


def store_path() -> Path:
    return _lit().CACHE / "oeis" / "collatz.json"


def get_raw(url: str) -> bytes:
    return _lit().fetch(url, pace="oeis", tries=2)


def a_number(n: Any) -> str:
    return f"A{int(n):06d}"


def parse_results(raw: bytes) -> list[dict[str, Any]]:
    """Entries of one search response (a bare list since 2024, {"results": [...]} before). HTML (a challenge page) raises."""
    if raw.lstrip()[:1] == b"<":
        raise OeisBlocked(
            "oeis: got an HTML page instead of JSON (Cloudflare challenge)"
        )
    d = json.loads(raw.decode("utf-8")) if raw.strip() else []
    res = d.get("results") if isinstance(d, dict) else d
    return [r for r in (res or []) if isinstance(r, dict) and r.get("number")]


def search(q: str, start: int, get: GetRaw) -> list[dict[str, Any]]:
    url = f"{BASE}/search?" + urllib.parse.urlencode(
        {"q": q, "fmt": "json", "start": start}
    )
    try:
        return parse_results(get(url))
    except urllib.error.HTTPError as e:
        if e.code == 403:
            raise OeisBlocked(
                "oeis: HTTP 403 (Cloudflare challenge); not routed around"
            ) from None
        raise


KEEP = (
    "number",
    "name",
    "data",
    "keyword",
    "offset",
    "author",
    "time",
    "created",
    "comment",
    "reference",
    "link",
    "xref",
    "formula",
)


def _slim(r: dict[str, Any]) -> dict[str, Any]:
    out = {k: r[k] for k in KEEP if k in r}
    out["id"] = a_number(r["number"])
    return out


def load() -> dict[str, Any]:
    try:
        d = json.loads(store_path().read_text())
        if isinstance(d.get("seqs"), dict):
            return d
    except (OSError, ValueError, AttributeError):
        pass
    return {"t": 0, "seqs": {}}


def save(d: dict[str, Any]) -> None:
    p = store_path()
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = str(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(d, f)
    os.replace(tmp, p)


def merge(entries: list[dict[str, Any]], now: float) -> tuple[list[str], list[str]]:
    """Add entries to the store; returns (new A-numbers, changed A-numbers)."""
    d = load()
    have: dict[str, Any] = d["seqs"]
    new: list[str] = []
    changed: list[str] = []
    for r in entries:
        s = _slim(r)
        a = s["id"]
        old = have.get(a)
        if old is None:
            s["t_first"] = now
            new.append(a)
        else:
            s["t_first"] = old.get("t_first", now)
            if {k: v for k, v in old.items() if k not in ("t_first", "t_seen")} != {
                k: v for k, v in s.items() if k not in ("t_first", "t_seen")
            }:
                changed.append(a)
        s["t_seen"] = now
        have[a] = s
    d["t"] = now
    save(d)
    return new, changed


def sync(
    get: GetRaw = get_raw,
    say: Callable[[str], None] = lambda m: None,
    now: float | None = None,
) -> dict[str, Any]:
    """Seeds by id, then each word query paged. Returns {total, new, changed, calls}. OeisBlocked leaves the store as it was."""
    t = now if now is not None else time.time()
    found: dict[str, dict[str, Any]] = {}
    calls = 0
    for a in SEEDS:
        for r in search(f"id:{a}", 0, get):
            found[a_number(r["number"])] = r
        calls += 1
    for q in QUERIES:
        for page in range(MAX_PAGES):
            rs = search(q, page * PAGE, get)
            calls += 1
            for r in rs:
                found[a_number(r["number"])] = r
            if len(rs) < PAGE:
                break
    new, changed = merge(list(found.values()), t)
    for a in new:
        say(f"oeis: new: {a} {found[a].get('name', '')[:70]}")
    return {
        "total": len(load()["seqs"]),
        "new": new,
        "changed": changed,
        "calls": calls,
    }


def import_file(path: Path, now: float | None = None) -> dict[str, Any]:
    """Load the JSON of a search saved by hand (same entry format). Entries only; nothing is fetched."""
    entries = parse_results(path.read_bytes())
    new, changed = merge(entries, now if now is not None else time.time())
    return {"total": len(load()["seqs"]), "new": new, "changed": changed, "calls": 0}


def describe(res: dict[str, Any]) -> str:
    bits = res["new"][:8]
    return (
        f"{res['total']} sequences; {len(res['new'])} new, {len(res['changed'])} changed"
        + (": " + ", ".join(bits) if bits else "")
    )


def _first_author(s: str) -> list[str]:
    s = re.sub(r"_", "", s or "").strip()
    return [s.split(",")[0][:60]] if s else []


def records() -> Iterator[dict[str, Any]]:
    """Unified-index records (statement/definition, local_only: CC BY-SA is not handled by the export)."""
    from principia.litkit import idents
    from principia.litsrc.base import record

    for a, r in sorted(load()["seqs"].items()):
        refs = "\n".join(
            str(x) for x in (r.get("reference") or []) + (r.get("link") or [])
        )
        found = idents.find_all(refs, ("doi", "arxiv"))
        links = [("cites", f"{s}:{v}") for s, vs in found.items() for v in vs[:5]]
        terms = [t for t in str(r.get("data") or "").split(",") if t][:TERMS]
        text = "\n".join(
            [", ".join(terms)]
            + [str(x) for x in (r.get("comment") or [])[:6]]
            + [str(x) for x in (r.get("formula") or [])[:3]]
        )
        kw = [k for k in str(r.get("keyword") or "").split(",") if k]
        yield record(
            "oeis",
            a,
            "statement",
            "definition",
            trust="curated",
            title=str(r.get("name") or a),
            text=text,
            url=f"{BASE}/{a}",
            date=str(r.get("created") or "")[:10] or None,
            updated=str(r.get("time") or "")[:10] or None,
            authors=_first_author(str(r.get("author") or "")),
            tags=["oeis", *kw],
            links=links,
            local_only=True,
            provenance={"label": LABEL},
            extra={"keywords": kw, "offset": r.get("offset"), "first_terms": terms},
        )


def main(argv: list[str] | None = None) -> int:
    """python -m principia.oeisidx sync | status | import FILE"""
    import argparse

    ap = argparse.ArgumentParser(prog="oeisidx", description=main.__doc__)
    ap.add_argument("cmd", choices=["sync", "status", "import"])
    ap.add_argument("file", nargs="?")
    a = ap.parse_args(argv)
    if a.cmd == "sync":
        try:
            print("oeis: " + describe(sync(say=print)))
        except OeisBlocked as e:
            print(f"{e}; store unchanged, {len(load()['seqs'])} sequences")
            return 1
    elif a.cmd == "import":
        if not a.file:
            ap.error("import needs FILE")
        print("oeis: " + describe(import_file(Path(a.file))))
    else:
        print(f"oeis: {len(load()['seqs'])} sequences stored")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
