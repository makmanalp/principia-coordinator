"""Corpus record keys: refuse a scheme with no id ('hal:'), which once held a real record (#524)."""

import re
import sys

_EMPTY = re.compile(r"(?:[A-Za-z][A-Za-z0-9_.-]*:)?\s*")


def empty_id(key: str | None) -> bool:
    """True for '', whitespace and a bare scheme such as 'hal:', 'doi:' or 'title:'."""
    return _EMPTY.fullmatch((key or "").strip()) is not None


def refuse(key: str | None, title: str | None, where: str) -> bool:
    """empty_id(key), warning (stderr) with the offending record's title when it is."""
    if not empty_id(key):
        return False
    msg = f"SKIPPED empty-id key {key!r} in {where}: {title or '(no title)'}"
    print(msg, file=sys.stderr, flush=True)
    return True


# Author lists OpenAlex has wrong, by corpus key: applied when INDEX.jsonl is built from snow.json, so a refetch can't
# bring the error back. Add a row only with a source outside OpenAlex.
AUTHOR_FIXES: dict[str, list[str]] = {
    # doi 10.1090/s0002-9939-06-08567-4: OpenAlex merges the son into Kenneth G. Monks; Crossref gives "Kenneth Monks"
    # and citing bibliographies (e.g. arXiv:1204.3904, by both) give K. M. Monks (#542)
    "W1554637149": ["Kenneth M. Monks"],
}


def authors(key: str, listed: list[str] | None) -> list[str]:
    """The record's authors: the correction for `key` when there is one, else what the source listed."""
    return AUTHOR_FIXES.get(key) or listed or []
