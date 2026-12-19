"""When did a prior-art source first enter our index or library? (backlog #379 step 2b)

"Our tools could have found it" has to be judged at the date a note was posted, not today. For a paper the evidence is, earliest wins:
  * work/corpus/added.tsv        corpus id -> date first added (kept since 16 Dec)
  * git history (pickaxe)        the first commit that mentions the paper's DOI / arXiv id / zenodo number in
                                 work/corpus/INDEX.jsonl, papers.tsv, added.tsv or work/library/INDEX.md
For a note the source is the note itself: first seen = its posting date. Day precision; a commit date is an upper bound on the
true first-seen date (the record can have been indexed earlier on a machine that committed later), so "not indexed at posting
time" is conservative in the wrong direction only by a few hours of local work. No evidence at all gives "unknown".
"""

from __future__ import annotations

import subprocess
from pathlib import Path

TRACKED = (
    "work/corpus/INDEX.jsonl",
    "work/corpus/papers.tsv",
    "work/corpus/added.tsv",
    "work/library/INDEX.md",
)


def needles(link: str) -> list[str]:
    """Strings to pickaxe for, most specific first: the DOI / arXiv id / zenodo number of a link."""
    from principia.rediscovery import link_keys

    out: list[str] = []
    for k in sorted(link_keys(link)):
        scheme, _, value = k.partition(":")
        if scheme == "doi" and "zenodo." in value:
            continue  # the zenodo number below is shorter and also matches the doi spelling
        out.append(value)
    for k in sorted(link_keys(link)):
        scheme, _, value = k.partition(":")
        if scheme == "zenodo":
            out.append(value)
    return list(dict.fromkeys(out))


def git_first_date(needle: str, repo: Path, files: tuple[str, ...] = TRACKED) -> str:
    """Date (YYYY-MM-DD) of the oldest commit whose diff adds or removes `needle` in one of the files; "" when none or no git."""
    if len(needle) < 6:
        return ""
    try:
        r = subprocess.run(
            ["git", "log", "--reverse", f"-S{needle}", "--format=%ad", "--date=short", "--", *files],
            cwd=repo, capture_output=True, text=True, timeout=60, check=False,
        )  # fmt: skip
    except (OSError, subprocess.SubprocessError):
        return ""
    lines = [x.strip() for x in r.stdout.splitlines() if x.strip()]
    return lines[0] if r.returncode == 0 and lines else ""


class FirstSeen:
    """Callable: (source_kind, source, source_date) -> (date, via). Caches per source; the git calls are the only cost (~0.1 s each)."""

    def __init__(
        self,
        added: dict[str, str] | None = None,
        repo: Path | None = None,
        use_git: bool = True,
    ) -> None:
        from principia import paths

        self.added = added or {}
        self.repo = repo or paths.ROOT
        self.use_git = use_git
        self._cache: dict[tuple[str, str], tuple[str, str]] = {}

    def __call__(
        self, kind: str, source: str, source_date: str = ""
    ) -> tuple[str, str]:
        key = (kind, source)
        if key not in self._cache:
            self._cache[key] = self._find(kind, source, source_date)
        return self._cache[key]

    def _find(self, kind: str, source: str, source_date: str) -> tuple[str, str]:
        if kind == "note":
            return (source_date[:10], "note_date") if source_date else ("", "")
        from principia.rediscovery import link_keys

        found: list[tuple[str, str]] = [
            (self.added[k][:10], "added.tsv")
            for k in link_keys(source)
            if self.added.get(k)
        ]
        if self.use_git:
            for n in needles(source):
                d = git_first_date(n, self.repo)
                if d:
                    found.append((d, "git:" + n))
        return min(found) if found else ("", "")


def findable(first_seen: str, note_date: str) -> str:
    """ "yes" when the source was in our index on or before the note's posting day, "no" when it arrived later, "unknown" without a date."""
    if not first_seen or not note_date:
        return "unknown"
    return "yes" if first_seen[:10] <= note_date[:10] else "no"
