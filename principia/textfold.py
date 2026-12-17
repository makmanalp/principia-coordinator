"""One shared text fold for local search: accents, case, hyphens/dashes/apostrophes.

"pro-etale", "pro-étale", "Pro–Étale", "pro etale" and "proetale" all find the same text.
  fold(s)       lowercase, accents removed, every dash/apostrophe variant -> one '-' / "'" 
  spaced(s)     fold with hyphens, underscores and apostrophes turned into spaces (word view)
  joined(s)     fold with hyphens, underscores and apostrophes deleted (so "pro-etale" -> "proetale")
  index_text(s) spaced + joined views in one string: a card's searchable body
  variants(t)   the forms of one query term to look for in a body made by index_text (or in plain text)
  has(t, body)  True when any variant of t occurs in body
"""
import re
import unicodedata

_DASHES = dict.fromkeys(map(ord, "‐‑‒–—―−﹘﹣－"), "-")
_QUOTES = dict.fromkeys(map(ord, "‘’‛ʼ′`"), "'")
_SEP = re.compile(r"[-_']+")
_WS = re.compile(r"\s+")


def fold(s):
    s = unicodedata.normalize("NFKD", s.lower()).translate(_DASHES).translate(_QUOTES)
    return "".join(ch for ch in s if not unicodedata.combining(ch))


def spaced(s):
    return _WS.sub(" ", _SEP.sub(" ", fold(s))).strip()


def joined(s):
    return _SEP.sub("", fold(s))


def index_text(s):
    f = fold(s)
    return _WS.sub(" ", _SEP.sub(" ", f)) + " \x00 " + _SEP.sub("", f)


def variants(t):
    f = fold(t).strip()
    out = [f]
    for v in (_WS.sub(" ", _SEP.sub(" ", f)).strip(), _SEP.sub("", f)):
        if v and v not in out:
            out.append(v)
    return out


def has(t, body):
    return any(v in body for v in variants(t))


def count(t, body):
    return max(body.count(v) for v in variants(t))
