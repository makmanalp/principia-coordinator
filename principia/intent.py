"""Query intent (#290, P5 of work/lit-design/ARCH-REVIEW-2026-12-17.md): one place that says what a query is.

  classify(q) -> "id" | "lean" | "claim" | "topic"

  id     a registry id typed alone (arXiv, DOI, note id n-..., part id m-..., Stacks tag, ISBN, ...): answered from the id
         map only, never by words. (principia.idents.parse)
  lean   Lean words or identifiers: `lean`, `mathlib`, a dotted or snake_case name (Nat.succ_le_of_lt, collatz_step_even),
         a CamelCase name, Lean syntax (:=, #check, @[...]). Formal records (Lean declarations and files) get a boost.
  claim  a full-proof / status claim sentence ("we prove the Collatz conjecture"): the credibility path (status pins).
  topic  everything else: today's path.

Operators ("phrase", -word, title:...) are parsed first (principia.qparse) and the words that remain are classified; a query
that carries operators is never an id.
"""
import re

_LEAN_WORD = re.compile(r"\b(?:lean|lean4|mathlib4?)\b", re.I)
_DOTTED = re.compile(r"(?<![\w.])[A-Za-z][\w']*(?:\.[A-Za-z_][\w']*)+(?![\w.])")
_SNAKE = re.compile(r"(?<![\w.])[a-z][a-z0-9]*(?:_[a-z0-9]+)+(?![\w.])")
_CAMEL = re.compile(r"(?<![\w.])[A-Z][a-z0-9]+(?:[A-Z][a-z0-9]+)+(?![\w.])")
_SYNTAX = re.compile(r":=|#(?:check|eval|print|reduce)\b|@\[|⊢|\bsorry\b|\bby\s+(?:simp|omega|decide|norm_num|rfl)\b")
_URLISH = re.compile(r"https?://|\b(?:www\.|doi\.org|arxiv\.org)")


def lean_signals(q):
    """The Lean-intent signals found in q (empty list: none)."""
    q = q or ""
    out = []
    if _LEAN_WORD.search(q):
        out.append("word")
    if _URLISH.search(q):
        return out
    if _SYNTAX.search(q):
        out.append("syntax")
    if _SNAKE.search(q):
        out.append("snake")
    for m in _CAMEL.finditer(q):  # CollatzConjecture, not a surname (LaDue, DeWeger, McKay)
        if len(m.group(0)) >= 10 or len(re.findall(r"[A-Z]", m.group(0))) >= 3:
            out.append("camel")
            break
    for m in _DOTTED.finditer(q):
        if not re.fullmatch(r"[A-Za-z]+\.\d+(?:\.\d+)*|[A-Za-z]\.[A-Za-z]\.?|(?:e|i)\.(?:e|g)\.?|(?:et|cf|vs|fig|thm|lem|prop|cor|sec|eq|no|pp)\.\w*", m.group(0), re.I):
            out.append("dotted")
            break
    return out


def classify(q):
    from principia import idents, qparse
    o = qparse.parse(q)
    if not o and idents.parse(q):
        return "id"
    plain = o.plain if o else (q or "")
    if lean_signals(plain):
        return "lean"
    from principia import credibility
    try:
        if credibility.claim_query(plain):
            return "claim"
    except Exception:
        pass
    return "topic"
