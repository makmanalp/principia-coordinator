"""`./p lit` sources as classes: metadata, quirks, search/sync/status/records (see base.py).

  get(name) -> Source        all() -> [Source] in lit.SOURCES order        names() -> [str]
"""
from principia.litsrc import gh, live, local
from principia.litsrc.base import (CORE, RESULT_HOOKS, CachedIndex, CardFile, CloneGrep, LiveApi, Source,  # noqa: F401
                                   SourceResult, Status, SyncResult, record)

_CLASSES = {c.name: c for c in live.SOURCES + gh.SOURCES + local.SOURCES}
ORDER = ["arxiv", "zbmath", "mo", "mse", "oeis", "crossref", "loogle", "leansearch", "fc", "oam", "fm", "reservoir", "pa", "ccc",
         "md", "atlas", "sc", "aac", "stacks", "hex", "rst", "anon", "gh", "ghrepo", "tc", "axiom", "palomar", "lts", "s2",
         "openalex", "exa", "cites", "refs", "corpus"]  # == lit.SOURCES order (tests check)
REGISTRY = {n: _CLASSES[n]() for n in ORDER}


def get(name):
    return REGISTRY[name]


def all():  # noqa: A001
    return list(REGISTRY.values())


def names():
    return list(REGISTRY)


from principia.litsrc import seen as _seen  # noqa: E402

RESULT_HOOKS.append(_seen.hook)
