import importlib  # noqa: F401


def test_init_writes_config(tmp_path, monkeypatch):
    import principia.init as init
    cfg = tmp_path / "principia.toml"
    monkeypatch.setattr(init, "DEFAULT_PATH", cfg)
    monkeypatch.setattr(init.paths, "LOG", tmp_path / "log")
    rc = init.main(["--user", "@Alice", "--project", "https://principia-math.com/projects/" + "a" * 32,
                    "--maintainers", "bob,@carol", "--yes"])
    assert rc == 0
    text = cfg.read_text()
    assert 'user = "Alice"' in text and 'project = "' + "a" * 32 + '"' in text
    assert '"bob", "carol"' in text
    assert (tmp_path / "log").is_dir()


def test_init_refuses_overwrite(tmp_path, monkeypatch):
    import principia.init as init
    cfg = tmp_path / "principia.toml"
    cfg.write_text("x")
    monkeypatch.setattr(init, "DEFAULT_PATH", cfg)
    assert init.main(["--user", "a", "--yes"]) == 1
    assert cfg.read_text() == "x"


def test_init_rejects_bad_project(tmp_path, monkeypatch):
    import principia.init as init
    monkeypatch.setattr(init, "DEFAULT_PATH", tmp_path / "p.toml")
    assert init.main(["--user", "a", "--project", "nope", "--yes"]) == 2
