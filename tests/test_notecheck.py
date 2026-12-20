from principia import notecheck


def test_check_limits():
    assert notecheck.check("t", "body")[0] == []
    assert notecheck.check("x" * 160, "b")[0] == []
    assert notecheck.check("x" * 161, "b")[0]  # #451: server cap is 160, not 200
    assert notecheck.check("t", "  ")[0]


def test_main_title_from_heading(tmp_path, capsys):
    f = tmp_path / "n.md"
    f.write_text("# Hello\n" + "word " * 100)
    assert notecheck.main(["check", "--file", str(f)]) == 0
    assert "OK" in capsys.readouterr().out
    assert notecheck.main(["--file", str(f), "--title", "y" * 300]) == 1
