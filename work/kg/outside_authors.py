"""Outside (literature) authors for the knowledge graph's "Outside authors" view.

build_data.py passes every non-process note that cites a paper; this module maps cited ids to corpus papers,
normalises author names conservatively and counts, per person: citing notes, papers, directions of those notes
and the Principia contributors who wrote them. Full author lists come from work/corpus/snow.json (local); the
public citation string (at most four names, "et al.") is the fallback. Stdlib only.
"""

import json
import os
import re
import unicodedata
from collections import Counter
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

MIN_NOTES, TOP = 2, 150  # authors kept: at least MIN_NOTES citing notes, at most TOP
RING = 12  # co-cited authors shown around an invitee's author view
PARTICLES = frozenset(
    "de del della der den da das di du la le van von el al ten ter".split()
)
TITLE_MAX = 110

# (note id, contributor, direction of the note or None, cited ids "arXiv:..." / "doi:...")
Citation = tuple[str, str, int | None, Sequence[str]]


@dataclass(frozen=True)
class Name:
    family: str  # folded
    given: tuple[str, ...]  # folded tokens; a single letter is an initial
    display: str  # "Given Family" as written


def fold(s: str) -> str:
    s = "".join(
        c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c)
    )
    return re.sub(r"[‐-―−]", "-", s).casefold()


def parse_name(raw: str) -> Name | None:
    """'Given Family' or 'Family, Given'; None for an empty string or 'et al.'."""
    s = re.sub(r"\([^)]*\)", " ", raw)
    s = re.sub(r"\s+et al\.?\s*$", "", " ".join(s.split())).strip(" ,;")
    if not s or fold(s) in ("et al.", "et al"):
        return None
    if "," in s:
        family, _, given = (x.strip() for x in s.partition(","))
    else:
        words = s.split()
        i = len(words) - 1
        while i > 1 and fold(words[i - 1]) in PARTICLES:
            i -= 1
        family, given = " ".join(words[i:]), " ".join(words[:i])
    toks = tuple(t for t in re.split(r"[\s.\-]+", fold(given.replace(",", " "))) if t)
    return Name(fold(family), toks, f"{given} {family}".strip())


def compatible(a: Name, b: Name) -> bool:
    """Same family name, a first given name on both sides, and no given token that contradicts."""
    if a.family != b.family or not a.given or not b.given:
        return False
    return all(
        x == y or (min(len(x), len(y)) == 1 and x[0] == y[0])
        for x, y in zip(a.given, b.given)
    )


def _best(names: Iterable[Name]) -> str:
    """The fullest spelling; mixed case before ALL CAPS, accented before plain."""

    def key(n: Name) -> tuple[int, int, bool, bool, str]:
        return (
            sum(len(t) > 1 for t in n.given),
            len(n.given),
            not any(len(w) > 3 and w.isupper() for w in n.display.split()),
            not n.display.isascii(),
            n.display,
        )

    return max(names, key=key).display


def merge_names(raws: Iterable[str]) -> dict[str, str]:
    """raw string -> the display name of its person.

    Full first names are placed before initials, longer forms first. A spelling joins a person only when it is
    compatible with every spelling of that person and with no other person: an ambiguous "J. Smith" (John and
    Jane both cited) stays on its own, and a surname alone never merges anything."""
    parsed = {r: n for r in raws if (n := parse_name(r)) is not None}
    uniq: dict[tuple[str, tuple[str, ...]], list[str]] = {}
    for r, n in parsed.items():
        uniq.setdefault((n.family, n.given), []).append(r)
    order = sorted(
        uniq,
        key=lambda k: (
            not (k[1] and len(k[1][0]) > 1),
            -len(k[1]),
            -sum(map(len, k[1])),
            k,
        ),
    )
    groups: dict[str, list[list[str]]] = {}  # family -> persons -> raw spellings
    for k in order:
        n = parsed[uniq[k][0]]
        people = groups.setdefault(k[0], [])
        fit = [p for p in people if all(compatible(n, parsed[r]) for r in p)]
        if len(fit) == 1:
            fit[0].extend(uniq[k])
        else:
            people.append(list(uniq[k]))
    out: dict[str, str] = {}
    for people in groups.values():
        for p in people:
            name = _best(parsed[r] for r in p)
            out.update(dict.fromkeys(p, name))
    return out


def norm_id(e: str) -> str:
    e = e.lower()
    m = re.match(r"doi:10\.48550/arxiv\.(.+)", e)
    return "arxiv:" + m.group(1) if m else e


def split_citation(au: str) -> list[str]:
    """Author part of a public citation string: a comma list, or one 'Family, Given' (Zenodo style)."""
    au = re.sub(r"\s+et al\.?$", "", au.strip())
    parts = [p for p in au.split(", ") if p]
    if len(parts) == 2 and (len(parts[0].split()) == 1 or parts[0].isupper()):
        return [au]
    return parts


def load_papers(corpus_dir: str) -> dict[str, dict[str, Any]]:
    """normalised cited id -> {key, t, y, au: [raw names], url} from index_public.jsonl (+ snow.json if there)."""
    snow: dict[str, Any] = {}
    p = os.path.join(corpus_dir, "snow.json")
    if os.path.exists(p):
        with open(p, encoding="utf-8") as fh:
            snow = json.load(fh).get("nodes", {})
    out: dict[str, dict[str, Any]] = {}
    with open(os.path.join(corpus_dir, "index_public.jsonl"), encoding="utf-8") as fh:
        for line in fh:
            r = json.loads(line)
            m = re.match(r"(.*?) \((\d{4})\) (.*)", r["citation"])
            au, year, rest = (
                (m.group(1), int(m.group(2)), m.group(3))
                if m
                else ("", r.get("year") or 0, r["citation"])
            )
            names = (snow.get(r["key"]) or {}).get("authors") or split_citation(au)
            title = (
                re.sub(r"\.\s+[^.]{2,90}$", "", rest).strip()
                if ". " in rest
                else rest.rstrip(".")
            )
            ids = r["ids"] if isinstance(r.get("ids"), dict) else {}
            arx, doi = str(ids.get("arxiv") or ""), str(ids.get("doi") or "")
            url = (
                f"https://arxiv.org/abs/{arx}"
                if arx
                else f"https://doi.org/{doi}"
                if doi
                else ""
            )
            rec = {
                "key": r["key"],
                "t": title[:TITLE_MAX],
                "y": year,
                "au": names,
                "url": url,
            }
            for i in (f"arxiv:{arx}" if arx else "", f"doi:{doi}" if doi else ""):
                if i:
                    out.setdefault(norm_id(i), rec)
    return out


@dataclass
class Person:
    name: str
    notes: set[str] = field(default_factory=set)
    papers: dict[str, dict[str, Any]] = field(default_factory=dict)
    dirs: Counter[int] = field(default_factory=Counter)
    who: Counter[str] = field(default_factory=Counter)


def aggregate(
    citing: Iterable[Citation], papers: Mapping[str, dict[str, Any]]
) -> list[Person]:
    """Every cited person, most citing notes first; a note counts once per person."""
    citing = list(citing)
    hits = [
        [papers[i] for i in {norm_id(e) for e in ext} if i in papers]
        for *_, ext in citing
    ]
    names = merge_names(a for hs in hits for p in hs for a in p["au"])
    out: dict[str, Person] = {}
    for (nid, who, direction, _), hs in zip(citing, hits):
        here: set[str] = set()
        for p in hs:
            for a in p["au"]:
                if a in names:
                    person = out.setdefault(names[a], Person(names[a]))
                    person.papers[p["key"]] = p
                    here.add(names[a])
        for nm in here:
            person = out[nm]
            if nid not in person.notes:
                person.notes.add(nid)
                person.who[who] += 1
                if direction is not None:
                    person.dirs[direction] += 1
    return sorted(out.values(), key=lambda p: (-len(p.notes), p.name))


def co_cited(
    people: Sequence[Person], notes: set[str], skip: Sequence[str]
) -> list[list[Any]]:
    """[[name, notes among `notes` that cite them]], the RING most cited, without the people spelled in `skip`."""
    own = [n for s in skip if (n := parse_name(s)) is not None]
    rows: list[tuple[str, int]] = []
    for p in people:
        me = parse_name(p.name)
        if me is None or any(compatible(me, o) for o in own):
            continue
        k = len(p.notes & notes)
        if k:
            rows.append((p.name, k))
    return [list(r) for r in sorted(rows, key=lambda r: (-r[1], r[0]))[:RING]]


def payload(people: Sequence[Person], drawn: Mapping[str, int]) -> dict[str, Any]:
    """Compact data.json block. a: [name, citing notes, [paper idx], [cluster, count, ...], [who idx, count, ...]];
    p: [title, year, url, graph node index or -1] (`drawn`: normalised id or url -> node index)."""
    keep = [p for p in people if len(p.notes) >= MIN_NOTES][:TOP]
    plist: list[list[Any]] = []
    pidx: dict[str, int] = {}
    who: list[str] = []
    rows = []
    for p in keep:
        ids = []
        for key, rec in sorted(
            p.papers.items(), key=lambda kv: (-(kv[1]["y"] or 0), kv[0])
        ):
            if key not in pidx:
                pidx[key] = len(plist)
                plist.append(
                    [rec["t"], rec["y"], rec["url"], drawn.get(rec["url"], -1)]
                )
            ids.append(pidx[key])
        dirs = [
            x
            for c, k in sorted(p.dirs.items(), key=lambda kv: (-kv[1], kv[0]))
            for x in (c, k)
        ]
        ws: list[int] = []
        for w, k in sorted(p.who.items(), key=lambda kv: (-kv[1], kv[0])):
            if w not in who:
                who.append(w)
            ws += [who.index(w), k]
        rows.append([p.name, len(p.notes), ids, dirs, ws])
    return {"a": rows, "p": plist, "w": who, "min": MIN_NOTES, "top": TOP}
