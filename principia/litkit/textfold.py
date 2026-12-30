"""One shared text fold for local search: accents, case, hyphens/dashes/apostrophes.

"pro-etale", "pro-étale", "Pro–Étale", "pro etale" and "proetale" all find the same text.
  fold(s)       lowercase, accents removed, every dash/apostrophe variant -> one '-' / "'" 
  spaced(s)     fold with hyphens, underscores and apostrophes turned into spaces (word view)
  joined(s)     fold with hyphens, underscores and apostrophes deleted (so "pro-etale" -> "proetale")
  index_text(s) spaced + joined views in one string: a card's searchable body
  variants(t)   the forms of one query term to look for in a body made by index_text (or in plain text)
  has(t, body)  True when any variant of t occurs in body
  canon(s)      fold + Collatz-type map spellings folded to one token: 3x+1, 3 x + 1, 3𝑥+1, 3X+1, $3x+1$, 3n+1, 3m+1 -> 3xp1
                (and 5x+1 -> 5xp1, 3x-1 -> 3xm1), and √ / \\sqrt / "square root" -> sqrt; used by the unified index at
                index AND query time
  fts_text(s)   canon + the joined form of each hyphenated word ("pro-etale" also as "proetale"): FTS input
"""
import re
import unicodedata

_DASHES = dict.fromkeys(map(ord, "‐‑‒–—―−﹘﹣－"), "-")
_QUOTES = dict.fromkeys(map(ord, "‘’‛ʼ′`"), "'")
_SEP = re.compile(r"[-_']+")
_WS = re.compile(r"\s+")


def fold(s: str) -> str:
    s = unicodedata.normalize("NFKD", s.lower()).translate(_DASHES).translate(_QUOTES)
    return "".join(ch for ch in s if not unicodedata.combining(ch))


def spaced(s: str) -> str:
    return _WS.sub(" ", _SEP.sub(" ", fold(s))).strip()


def joined(s: str) -> str:
    return _SEP.sub("", fold(s))


def index_text(s: str) -> str:
    f = fold(s)
    return _WS.sub(" ", _SEP.sub(" ", f)) + " \x00 " + _SEP.sub("", f)


def variants(t: str) -> list[str]:
    f = fold(t).strip()
    out = [f]
    for v in (_WS.sub(" ", _SEP.sub(" ", f)).strip(), _SEP.sub("", f)):
        if v and v not in out:
            out.append(v)
    return out


def has(t: str, body: str) -> bool:
    return any(v in body for v in variants(t))


def count(t: str, body: str) -> int:
    return max(body.count(v) for v in variants(t))


_MAP = re.compile(r"(?<![\w.^/])(\d{1,3})\s*(?:\\,|\\cdot|\*|\u00b7)?\s*([xnm])\s*(\+|-|\\pm|\u00b1)\s*(\d{1,3})(?![\w.])")
_SIGN = {"+": "p", "-": "m", "\\pm": "pm", "\u00b1": "pm"}


def map_token(a: str, sign: str, b: str) -> str:
    return f"{a}x{_SIGN.get(sign, 'p')}{b}"


_SQRT = re.compile(r"\u221a|\\sqrt(?![a-z])|\bsquare[\s-]+roots?\b")


# Common LaTeX in titles and bodies -> the words a query would use (#593: a page retitled "Floor- \\sqrt{3} Halving Map"
# with "\\lfloor n\\sqrt{3} \\rfloor" in its text must meet "floor(n√3)"). A small table, not a TeX parser.
_TEX_WORDS = {"lfloor": " floor ", "rfloor": " floor ", "lceil": " ceil ", "rceil": " ceil ", "\u230a": " floor ", "\u230b": " floor ",
              "\u2308": " ceil ", "\u2309": " ceil "}
_TEX = re.compile(r"\\(lfloor|rfloor|lceil|rceil)\b|([\u230a\u230b\u2308\u2309])")
_TEX_NOISE = re.compile(r"\\(?:left|right|cdot|mathrm|mathbf|mathit|mathbb|mathcal|text|operatorname|displaystyle)(?![a-z])|\\[ ,;:!]|[$]")


def _tex(c: str) -> str:
    c = _TEX.sub(lambda m: _TEX_WORDS[m.group(1) or m.group(2)], c)
    return _TEX_NOISE.sub(" ", c)


def canon(s: str | None) -> str:
    """fold(s) with every spelling of an affine map ax+b (variable x or n) replaced by one token, e.g. 3xp1,
    every square root (√, \\sqrt, "square root") by the word sqrt ("floor-√3" and "floor of square root of 3" meet), and
    common LaTeX by plain words (\\lfloor, \\rfloor, ⌊ -> floor; \\lceil.. -> ceil; $, \\left, \\cdot, \\mathrm.. dropped)."""
    c = _MAP.sub(lambda m: " " + map_token(m.group(1), m.group(3), m.group(4)) + " ", fold(s or ""))
    if "\\" in c or "$" in c or "\u230a" in c or "\u2308" in c or "\u230b" in c or "\u2309" in c:
        c = _tex(c)
    return _SQRT.sub(" sqrt ", c) if ("\u221a" in c or "sqrt" in c or "square" in c) else c


_HYPH = re.compile(r"\b\w+(?:['-]\w+)+\b")


def fts_text(s: str | None) -> str:
    c = canon(s)
    extra = {_SEP.sub("", w) for w in _HYPH.findall(c)}
    return c + (" " + " ".join(sorted(extra)) if extra else "")
