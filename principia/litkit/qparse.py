"""Search operators in a query (#299). Stdlib only; used by the unified index (principia/unified.py).

  "quoted phrase"     the exact phrase is required (FTS5 phrase; a record's fields or its body text)
  -word, -"phrase"    records holding it are excluded
  title:word          the word is required in the title        title:"two words" for a phrase
  author:name         an author's name contains it
  year:2020  year:2000-2010  year:2000..  year:..1990      publication years
  source:stacks  kind:formal  type:lemma  status:open  trust:refereed    the same filters as --source/--kind/--type
  tier:fringe  tier:core  -tier:fringe    the corpus tier (fringe = metadata-only neighbours of the corpus)

A query without any operator comes back unchanged (the same string, no filters added), so unquoted queries rank as before.
A `-` counts as an operator only at a word start followed by a letter or a quote ("-adic" is one, "p-adic", "3x-1", "-5" are
not); an unbalanced quote is dropped and the rest read as plain words.
"""
import re
from typing import Any

QUOTES = '"“”„«»'
FIELDS = {"title", "author", "year", "source", "kind", "type", "status", "trust", "tier"}
_PAT = re.compile(r'(?P<neg>(?<!\S)-)?(?:(?P<field>[a-z]+):)?(?:["“„«](?P<q>[^"“”„«»]*)["”»]|(?P<w>[^\s"“”„«»]+))')
_YEAR = re.compile(r"^(\d{4})?(?:\s*(?:\.\.|-|–)\s*(\d{4})?)?$")


class Ops:
    """plain: the query without operators; phrases/exclude/title/author: lists of texts; filters: filter dict entries."""

    def __init__(self) -> None:
        self.plain = ""
        self.phrases, self.exclude, self.title, self.author = [], [], [], []
        self.filters = {}

    def __bool__(self) -> bool:
        return bool(self.phrases or self.exclude or self.title or self.author or self.filters)

    def apply(self, filters: dict[str, Any] | None) -> dict[str, Any]:
        """The caller's filter dict plus ours (a copy; explicit filters of the caller win over source:/kind:/... words)."""
        f = dict(filters or {})
        for k, v in self.filters.items():
            f.setdefault(k, v)
        for key, vals in (("phrases", self.phrases), ("exclude", self.exclude), ("title_has", self.title),
                          ("author_has", self.author)):
            if vals:
                f[key] = list(f.get(key, [])) + vals
        return f


def has_ops(q: str | None) -> bool:
    return bool(q) and bool(re.search(r'["“”„«»]|(?<!\S)-[^\W\d_]|(?<!\S)(?:%s):\S' % "|".join(FIELDS), q))


def parse(q: str) -> Ops:
    """-> Ops (ops.plain == q when there is no operator)."""
    o = Ops()
    q = q or ""
    if not has_ops(q):
        o.plain = q
        return o
    # an odd number of quote marks: the last one is a typo, not an operator
    marks = [m.start() for m in re.finditer('["“”„«»]', q)]
    if len(marks) % 2:
        q = q[:marks[-1]] + " " + q[marks[-1] + 1:]
    keep, pos = [], 0
    for m in _PAT.finditer(q):
        keep.append(q[pos:m.start()])
        pos = m.end()
        neg, field, quoted, word = m.group("neg"), m.group("field"), m.group("q"), m.group("w")
        text = (quoted if quoted is not None else word or "").strip()
        raw = m.group(0)
        if field and field not in FIELDS:  # "foo:bar" is just text
            keep.append(raw)
            continue
        if neg and quoted is None and not re.match(r"[^\W\d_]", text):  # -5, -3x: not an exclusion
            keep.append(raw)
            continue
        if field in ("year",) and quoted is None:
            y = _YEAR.match(text)
            if y and (y.group(1) or y.group(2)):
                lo = int(y.group(1)) if y.group(1) else None
                hi = int(y.group(2)) if y.group(2) else (lo if ".." not in text and "-" not in text and "–" not in text else None)
                o.filters["years"] = (lo, hi)
                continue
            keep.append(raw)
            continue
        if field == "tier" and text:  # tier:fringe, tier:core, -tier:fringe (a fringe record is a metadata-only neighbour)
            o.filters["not_tier" if neg else "tier"] = text.lower()
            continue
        if field in ("source", "kind", "type", "status", "trust") and text:
            o.filters[field] = text.lower()
            continue
        if neg:
            if field == "title" or field == "author":
                keep.append(raw)  # no negated fields
            elif text:
                o.exclude.append(text)
            continue
        if field == "title" and text:
            o.title.append(text)
            continue
        if field == "author" and text:
            o.author.append(text)
            continue
        if quoted is not None:
            if text:
                o.phrases.append(text)
            continue
        keep.append(raw)
    keep.append(q[pos:])
    o.plain = re.sub(r"\s+", " ", "".join(keep)).strip()
    return o


def split(q: str, filters: dict[str, Any] | None = None) -> tuple[str, dict[str, Any] | None]:
    """(scoring text, filters) for the unified index: the plain words plus the words of phrases and title: values (they
    score too; exclusions do not), and the caller's filters plus the operators'. Unchanged inputs when q has no operator."""
    o = parse(q)
    if not o:
        return q, filters
    return " ".join([o.plain] + o.phrases + o.title).strip(), o.apply(filters)
