"""Numbers as typed index tokens (P7 of work/lit-design/ARCH-REVIEW-2026-12-17.md).

A constant is written many ways: 0.84, x^0.84, x^{0.84}, 21/25, \\frac{21}{25}; log_2 3 = log2(3) = log 3 / log 2 =
1.58496...; c > log 3/log 4 ~ 0.7925 vs 0.79248. The FTS tokenizer splits "0.84" at the point and a bare number carries no
precision, so numbers get their own field made of canonical tokens: `n0p84`, `n1p58496`, `n196609`.

  tokens(text, cap=CAP) -> [token]   the same function indexes a record and parses a query

Rules: a decimal keeps its digits without trailing zeros (0.8400 = 0.84) and needs >= 2 of them; a longer decimal also
emits its truncations at 3..6 digits (0.9499555 -> n0p9499555, n0p949955, n0p94995, n0p9499, n0p949), so a paper writing
0.94995 and a note writing 0.9499555 share a token. A computed value (fraction, log ratio, 2^{0.05}) is turned into a decimal
and emits both the truncated and the rounded forms at 3..5 digits, because authors round either way. Integers of 5+ digits
count (hub constants like 196609 get a low idf by themselves). Ids are never constants: arXiv, DOI, Zbl, MR, ISBN, ORCID,
OEIS, Stacks and other registry ids (principia.idents) and URLs are blanked first; 4-digit numbers (years) and 1-digit
decimals ("Theorem 1.3", "0.5") are not constants. A record keeps at most CAP distinct values.
"""
import math
import re
from fractions import Fraction

CAP = 60
MIN_DEC = 2          # decimals shorter than this are not constants (0.5, Lemma 1.3)
PREFIX_LO, PREFIX_HI = 3, 6

_ID_SCHEMES = ("doi", "arxiv", "zenodo", "openalex", "s2", "zbmath", "mr", "hal", "isbn", "orcid", "oeis", "stacks",
               "github", "principia", "url")
_idpat = None


def _id_pattern():
    global _idpat
    if _idpat is None:
        from principia import idents
        parts = []
        for n in _ID_SCHEMES:
            s = idents.SCHEMES[n]
            parts.append(f"(?i:{s.find.pattern})" if s.find.flags & re.I else f"(?:{s.find.pattern})")
        _idpat = re.compile("|".join(parts))
    return _idpat


def mask_ids(text):
    """text with every registry id and URL replaced by spaces (same length)."""
    from principia import corpus  # the shared id masker (also bare arXiv ids, hex runs); ours adds URLs, repos, principia ids
    return _id_pattern().sub(lambda m: " " * len(m.group(0)), corpus.mask_ids(text))


_SECTION = re.compile(r"(?:theorem|thm|lemma|proposition|prop|corollary|cor|section|sec|chapter|remark|definition|def|"
                      r"example|table|figure|fig|equation|eq|conjecture|problem|claim|step|part|version|tag|page|"
                      r"pp|vol|no|§)\.?\s*$", re.I)
_FRAC = re.compile(r"\\[dt]?frac\s*\{\s*(\d{1,6})\s*\}\s*\{\s*(\d{1,6})\s*\}|(?<![\w.^/\\])(\d{1,6})\s*/\s*(\d{1,6})(?![\w./])")
_LOGBASE = r"(?:\\)?(?:log|ln)"
_LOGRATIO = re.compile(rf"(?:\\frac\s*\{{\s*)?{_LOGBASE}\s*\(?\s*(\d+)\s*\)?\s*(?:\}}\s*\{{|/)\s*{_LOGBASE}\s*\(?\s*(\d+)\s*\)?\s*\}}?")
_LOGB = re.compile(rf"{_LOGBASE}\s*(?:_\s*\{{?\s*(\d+)\s*\}}?|(\d+)(?=\s*\())\s*\(?\s*(\d+)\s*\)?")
_POW = re.compile(r"(?<![\w.])(\d{1,4})\s*\^\s*\{?\s*(-?\d*\.\d+)\s*\}?")
_DEC = re.compile(r"(?<![\w.])(\d{1,6})\.(\d{2,})(?![\w]|\.\d)")
_INT = re.compile(r"(?<![\w.])(\d{5,})(?![\w]|\.\d)")


def _blank(text, m):
    return text[:m.start()] + " " * (m.end() - m.start()) + text[m.end():]


def _dec_tokens(ip, dp, computed=False):
    """Tokens of the decimal ip.dp (digit strings)."""
    dp = dp.rstrip("0") or "0"
    ip = ip.lstrip("0") or "0"
    if len(dp) < MIN_DEC:
        return []
    out = [f"n{ip}p{dp}"]
    for k in range(PREFIX_LO, min(len(dp), PREFIX_HI + 1)):
        out.append(f"n{ip}p{dp[:k]}")
    return out


def value_tokens(v):
    """Tokens of a computed real v (truncated and rounded to 3..5 digits, plus the 6-digit truncation)."""
    if not math.isfinite(v) or v <= 0 or v >= 1e6:
        return []
    s = f"{v:.9f}"
    ip, dp = s.split(".")
    out = _dec_tokens(ip, dp[:6], True)
    for k in (3, 4, 5):
        r = f"{round(v, k):.{k}f}"
        a, b = r.split(".")
        out += _dec_tokens(a, b)
    return list(dict.fromkeys(out))


def _exact_decimal(fr):
    """'ip.dp' when the fraction is a terminating decimal with 2..9 digits (21/25 -> 0.84), else None."""
    d = fr.denominator
    for p in (2, 5):
        while d % p == 0:
            d //= p
    if d != 1:
        return None
    for k in range(MIN_DEC, 10):
        n = fr * 10 ** k
        if n.denominator == 1:
            s = str(int(n)).rjust(k + 1, "0")
            return s[:-k], s[-k:]
    return None


# European decimal comma: x^0,84, 0,9499. Not a thousands separator (1,000; 196,609: one digit, then exactly 3), not a list
# element ("1,2,3", "3,14,15") and not a pair of a list inside words ("a1,25").
_COMMA = re.compile(r"(?<![\w.,])(\d),(\d{2,})(?![\w]|,\d|\.\d)")


def comma_decimals(text):
    """text with decimal commas written as points (same length minus nothing: ',' -> '.')."""
    return _COMMA.sub(lambda m: m.group(0) if len(m.group(2)) == 3 and m.group(1) != "0" else m.group(1) + "." + m.group(2),
                      text or "")


def numbers(text, cap=CAP):
    """[(canonical value key, [tokens])] in order of appearance, closed forms evaluated, at most `cap` values."""
    t = comma_decimals(mask_ids(text or ""))
    out = []

    def emit(key, toks):
        if toks and len(out) < cap:
            out.append((key, toks))

    # closed forms first (their digits must not be read again as plain numbers)
    for m in list(_LOGRATIO.finditer(t)):
        a, b = int(m.group(1)), int(m.group(2))
        if a > 1 and b > 1 and a != b:
            emit(f"log{a}/log{b}", value_tokens(math.log(a) / math.log(b)))
    t = _LOGRATIO.sub(lambda m: " " * len(m.group(0)), t)
    for m in list(_LOGB.finditer(t)):
        b, a = int(m.group(1) or m.group(2)), int(m.group(3))
        if a > 1 and b > 1 and a != b:
            emit(f"log_{b}({a})", value_tokens(math.log(a) / math.log(b)))
    t = _LOGB.sub(lambda m: " " * len(m.group(0)), t)
    for m in list(_POW.finditer(t)):
        try:
            v = float(m.group(1)) ** float(m.group(2))
        except (OverflowError, ValueError):
            continue
        if float(m.group(2)) != int(float(m.group(2))) or float(m.group(2)) < 0:
            emit(f"{m.group(1)}^{m.group(2)}", value_tokens(v))
    t = _POW.sub(lambda m: " " * len(m.group(0)), t)
    for m in list(_FRAC.finditer(t)):
        p, q = int(m.group(1) or m.group(3)), int(m.group(2) or m.group(4))
        if q > 1 and p != q and q <= 100000 and not (m.group(3) and _SECTION.search(t[max(0, m.start() - 14):m.start()])):
            fr = Fraction(p, q)
            ex = _exact_decimal(fr)
            if ex:
                emit(f"{ex[0]}.{ex[1].rstrip('0')}", _dec_tokens(*ex))
            else:
                emit(f"{p}/{q}", value_tokens(p / q))
    t = _FRAC.sub(lambda m: " " * len(m.group(0)), t)
    # plain decimals and long integers
    for m in _DEC.finditer(t):
        if _SECTION.search(t[max(0, m.start() - 14):m.start()]):
            continue
        toks = _dec_tokens(m.group(1), m.group(2))
        emit(f"{m.group(1)}.{m.group(2).rstrip('0')}", toks)
    for m in _INT.finditer(t):
        emit(m.group(1).lstrip("0"), [f"n{m.group(1).lstrip('0')}"])
    # dedupe by key, keep order
    seen, res = set(), []
    for k, toks in out:
        if k not in seen:
            seen.add(k)
            res.append((k, toks))
    return res[:cap]


def tokens(text, cap=CAP):
    """Flat, deduplicated token list for the numbers of `text` (index side and query side)."""
    out = []
    for _, toks in numbers(text, cap):
        for tk in toks:
            if tk not in out:
                out.append(tk)
    return out
