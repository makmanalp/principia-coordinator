from principia import partwatch


def test_stale_ids_lists_state_entries_missing_from_full_list():
    state = {"a": {"s": "open"}, "b": {"s": "open"}, "_open_since": {"b": 1}, "c": {"s": "done"}}
    assert partwatch.stale_ids(state, [{"id": "a"}, {"id": "c"}]) == ["b"]


def test_full_refresh_replaces_state(monkeypatch):
    monkeypatch.setattr(partwatch.api, "parts", lambda *a, **k: {"parts": [{"id": "a", "status": "open"}]})
    partwatch.ARGV[:] = ["--full"]
    out = partwatch.fetch({"a": {"s": "open"}, "gone": {"s": "open"}})
    assert [p["id"] for p in out] == ["a"] and partwatch.FULL_AT[0] > 0
    partwatch.ARGV[:] = []
