"""Shared "is this paper about Collatz-type maps?" filter (used by work/corpus/new_digest.py and `prior --sweep`).
A paper counts when a Collatz-type term (Collatz, 3x+1, Syracuse, hailstone, Terras, stopping time, qx+r) appears in its
citation/title or abstract after the other senses of the name are blanked out: Collatz-Wielandt (Perron-Frobenius,
tensor/spectral theory)."""
import re

ONTOPIC = re.compile(r'collatz|3\s*[xn]\s*[+±-]\s*\d|syracuse|(?<![a-z])terras(?![a-z])|stopping time|\bqx\s*\+', re.I)
# "hailstone" alone is also meteorology (ice-nucleating particles in hailstones): it counts only as the sequence/numbers
# ("hailstone sequence"), never in a weather context; next to Collatz/Syracuse/3x+1 the other term decides.
HAIL_SEQ = re.compile(r'hailstone[\s\-]+(?:sequences?|numbers?|maps?|functions?|problems?|conjectures?|process(?:es)?|trajector\w+|iterat\w+|orbits?)', re.I)
WEATHER = re.compile(r'atmospher|meteorolog|\bice\b|ice-nucle|hail\s*storms?|hailstorms?|thunderstorm|cloud|precipitation|radar|aerosol|rainfall|\bweather|convective', re.I)
OFFSENSE = re.compile(r'collatz[\s\-–—]+wielandt', re.I)


def on_topic_text(text):
    """True if text has a Collatz-type term once Collatz-Wielandt is removed."""
    t = OFFSENSE.sub('', text or '')
    if ONTOPIC.search(t):
        return True
    return bool(HAIL_SEQ.search(t)) and not WEATHER.search(t)


def on_topic_record(r):
    """Corpus record (citation + abstract); seed papers always count."""
    if r.get('seed') in (True, 'True'):
        return True
    return on_topic_text((r.get('citation') or '') + ' ' + (r.get('abstract') or ''))


def off_sense_record(r):
    """Stricter test for prior --sweep: True only when the record shows the OTHER sense of the name (Collatz-Wielandt)
    and no Collatz-type term remains. Papers that merely lack a literal Collatz term (Wirsching, Abram-Lagarias) are kept."""
    if r.get('seed') in (True, 'True'):
        return False
    t = (r.get('citation') or '') + ' ' + (r.get('abstract') or '')
    return bool(OFFSENSE.search(t)) and not on_topic_text(t)


NONCOLLATZ_SOURCES = ("stacks",)  # local sources that are never Collatz-type prior art (a Stacks Project lemma)
_SRC_TAG = re.compile(r'^\[(\w+)[ \]]')


def non_collatz_source(r):
    """True for a record of a source that cannot hold Collatz-type prior art: unified rows that are not corpus papers carry
    their source in the citation as "[stacks statement/lemma] name"."""
    m = _SRC_TAG.match((r.get('citation') or '').strip())
    return bool(m) and m.group(1) in NONCOLLATZ_SOURCES


_AUDIT_TITLE = re.compile(r'^\W*\[literature', re.I)


def audit_of(text, citation):
    """True when the note is a "[literature...]" pin/audit note whose title names the author of the matched paper
    (Knight pin, Gu Table 4, Manoharan check): it restates the paper it audits, so the match is not prior art."""
    head = (text or '').lstrip()[:400].split('\n', 1)[0]
    if not _AUDIT_TITLE.match(head):
        return False
    authors = re.split(r'\s*\(\d{4}', citation or '', maxsplit=1)[0]
    names = {w.lower() for w in re.findall(r"[^\W\d_]{2,}", authors)}
    names -= {'the', 'and', 'jeffrey', 'claude', 'olivier'}
    return any(re.search(rf'\b{re.escape(n)}', head.lower()) for n in names)
