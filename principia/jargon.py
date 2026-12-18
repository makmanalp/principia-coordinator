"""jargon: translate project terms into outside terms before prior-art matching (map parsed from docs/ROSETTA.md).

A note that says "pair coalescence" will not match a paper that says "coalescence of orbits": the project's own
names are noise to the corpus. `translate(text)` swaps each known project term for the first outside term of its
Rosetta row. Only multi-word terms (a single word is too often plain English) that are not on STOP are kept, and
only rows graded Same / Special case / Cousin. Used by principia/prior_sweep.py as a second ranking pass.
"""
import pathlib
import re

from principia import paths

# multi-word terms that are plain English or too generic to translate
STOP = {"open balls", "off leaves", "the two", "pair state", "chain state", "finite certificate", "census drop",
        "random parities", "positive proportion", "sum rule", "ray under random parities", "threshold-9 predictor"}
# hand overrides where the Rosetta cell does not start with a usable outside term
EXTRA = {"pair coalescence": "coalescence of orbits", "pair walk": "coalescence of orbits Markov chain on pairs",
         "pair link": "coalescence of orbits"}
FUNC = {"and", "by", "of", "vs", "at", "out", "the", "for", "with", "in", "on", "to", "is", "a"}
_CACHE = {}


def _short(ext):
    """First outside term of an external-equivalent cell: up to the first ';', ' (' or ', ', first '/' alternative."""
    e = re.sub(r"</?[a-zA-Z]+>", "", ext or "")
    e = re.split(r";|:\s|\s\(|,\s|\s/\s|\s<->\s|\s<=>\s|\s=\s|\s-\s", e)[0]
    e = e.replace('"', "").replace("“", "").replace("”", "").strip(" .:")
    low = e.lower()
    if not e or low.startswith(("no ", "none", "(see", "see ", "our ")) or len(e) < 4:
        return ""
    if "ledger" in low or not re.search(r"[A-Za-z]{4,}", e):
        return ""
    return e if len(e) <= 70 else e[:70].rsplit(" ", 1)[0]


def _pieces(term):
    head = term or ""
    while True:  # drop (nested) parentheticals, innermost first
        new = re.sub(r"\([^()]*\)", " ", head)
        if new == head:
            break
        head = new
    for p in re.split(r"\s*(?:,|/|;| ~ )\s*", head):
        p = " ".join(p.replace("★", " ").split()).strip(" .:\"'")
        yield p


def _ok(p):
    if p.lower() in STOP:
        return False
    words = p.split()
    return (2 <= len(words) <= 4 and len(p) >= 8 and not set(w.lower() for w in words) & FUNC
            and all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]{2,}", w) for w in words))


def parse(text):
    """-> {project term (lowercase): outside term} from a Rosetta markdown text."""
    from principia import rosetta
    rows, _ = rosetta.parse_text(text)
    out = {}
    for r in rows:
        if r["kind"] != "row" or not re.match(r"(same|special|cousin)", r["status"].lower()):
            continue
        ext = _short(r["external"])
        if not ext:
            continue
        for p in _pieces(r["term"]):
            if _ok(p) and p.lower() != ext.lower():
                out.setdefault(p.lower(), ext)
    out.update(EXTRA)
    return out


def load(path=None):
    p = path or paths.ROOT / "docs" / "ROSETTA.md"
    key = str(p)
    if key not in _CACHE:
        try:
            _CACHE[key] = parse(pathlib.Path(p).read_text(encoding="utf-8"))
        except OSError:
            _CACHE[key] = {}
    return _CACHE[key]


def translate(text, mapping=None):
    """-> (text with project terms replaced by outside terms, ["term -> outside", ...] substitutions used)."""
    m = load() if mapping is None else mapping
    subs = []
    if not m or not text:
        return text, subs
    terms = sorted(m, key=len, reverse=True)
    rx = re.compile(r"\b(" + "|".join(re.escape(t).replace(r"\ ", r"[\s-]+") for t in terms) + r")\b", re.I)

    def rep(mo):
        k = " ".join(re.split(r"[\s-]+", mo.group(1).lower()))
        ext = m.get(k) or m.get(mo.group(1).lower())
        if not ext:
            return mo.group(1)
        s = f"{k} -> {ext}"
        if s not in subs:
            subs.append(s)
        return ext
    return rx.sub(rep, text), subs
