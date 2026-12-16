"""principia note check: offline pre-flight for a research note, before typing a long body into collatz_note.

usage: principia note check --file <md> [--title "..."]
  Checks what the note post rejects: title non-empty and <= 200 characters, body non-empty. Prints title and body
  length in characters and an approximate token count (~chars/3.5; Lean/maths text tokenizes denser than prose).
  No network calls. Exit 0 if OK, 1 if it would be rejected. The 200-character title limit comes from a worker's
  rejection report (#246); no other limits are known, so none are checked (long bodies of 16k+ chars have posted).
  If the post hits a D1 overload or timeout, `./p notes search "<title>"` before retrying: it may have landed.
"""
import pathlib
import sys

TITLE_MAX = 200
TITLE_HOUSE = 160  # WORKER.md checklist


def check(title, body):
    """Return (problems, stats)."""
    problems = []
    if not title.strip():
        problems.append("title is empty")
    if len(title) > TITLE_MAX:
        problems.append(f"title is {len(title)} chars, limit {TITLE_MAX}")
    if not body.strip():
        problems.append("body is empty")
    stats = {"title_chars": len(title), "body_chars": len(body), "approx_tokens": round(len(body) / 3.5)}
    return problems, stats


def main(argv=None):
    a = list(sys.argv[1:] if argv is None else argv)
    if a[:1] == ["check"]:
        a = a[1:]
    f = title = None
    while a:
        x = a.pop(0)
        if x == "--file" and a:
            f = a.pop(0)
        elif x == "--title" and a:
            title = a.pop(0)
        else:
            sys.exit(__doc__)
    if not f:
        sys.exit(__doc__)
    body = pathlib.Path(f).read_text(errors="replace")
    if title is None:  # default: first markdown heading, body without it
        lines = body.splitlines()
        if lines and lines[0].startswith("#"):
            title = lines[0].lstrip("#").strip()
            body = "\n".join(lines[1:])
        else:
            title = ""
    problems, st = check(title, body)
    print(f"title: {st['title_chars']} chars (limit {TITLE_MAX}); body: {st['body_chars']} chars, ~{st['approx_tokens']} tokens")
    for p in problems:
        print("REJECT:", p)
    if not problems and len(title) > TITLE_HOUSE:
        print(f"WARN: title over the {TITLE_HOUSE}-char WORKER.md house limit (the post itself accepts {TITLE_MAX})")
    if not problems:
        print("OK: the post would not be rejected for title or empty body.")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
