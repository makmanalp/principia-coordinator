"""Shared "is this paper about Collatz-type maps?" filter (used by work/corpus/new_digest.py and `prior --sweep`).
A paper counts when a Collatz-type term (Collatz, 3x+1, Syracuse, hailstone, Terras, stopping time, qx+r) appears in its
citation/title or abstract after the other senses of the name are blanked out: Collatz-Wielandt (Perron-Frobenius,
tensor/spectral theory)."""
import re

ONTOPIC = re.compile(r'collatz|3\s*[xn]\s*[+±-]\s*\d|syracuse|hailstone|\bterras\b|stopping time|\bqx\s*\+', re.I)
OFFSENSE = re.compile(r'collatz[\s\-–—]+wielandt', re.I)


def on_topic_text(text):
    """True if text has a Collatz-type term once Collatz-Wielandt is removed."""
    return bool(ONTOPIC.search(OFFSENSE.sub('', text or '')))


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
