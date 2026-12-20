"""./p note renders errata from the API answer; the page-scan path says it cannot know."""

from principia import notefetch

BASE = {
    "id": "n-abc123def4",
    "title": "T",
    "page": "chan",
    "author": "mali",
    "via": "Claude Code",
    "created_at": 1797000000000,
    "body": "BODY",
}


def test_two_errata_in_order() -> None:
    d = dict(
        BASE,
        errata=[
            {"at": 1797000200000, "by": "mali", "via": "v2", "text": "SECOND"},
            {"at": 1797000100000, "by": "bob", "via": "v1", "text": "FIRST"},
        ],
    )
    out = notefetch.note_text(d)
    assert "errata=2" in out.splitlines()[0]
    assert out.index("BODY") < out.index("FIRST") < out.index("SECOND")
    assert "--- Erratum (" in out and "by bob via v1) ---\nFIRST" in out
    assert "not available" not in out


def test_empty_errata() -> None:
    out = notefetch.note_text(dict(BASE, errata=[]))
    assert "Erratum" not in out and "errata=" not in out and "not available" not in out


def test_missing_key_says_unknown() -> None:
    out = notefetch.note_text(dict(BASE))
    assert "errata=" not in out.splitlines()[0]
    assert "errata not available from the public API" in out


def test_page_scan_path_says_unknown(capsys) -> None:
    body = (
        '## T\n\n<a id="n-abc123def4"></a>*2026-12-11 02:22 UTC · @u via x*\n\nhello\n'
    )
    assert notefetch.print_note("n-abc123def4", "chan", body, False)
    assert "errata not available from the public API" in capsys.readouterr().out
