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
