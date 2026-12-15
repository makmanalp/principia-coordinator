import datetime

from principia import begin

NOW = datetime.datetime(2026, 12, 15, 15, 0, tzinfo=datetime.timezone.utc)
ROWS = [{"worker": "Dingus90", "part": "p-1", "outcome": "released", "end": "2026-12-15T10:00:00.000Z", "note": "x"},
        {"worker": "Old", "part": "p-2", "outcome": "done", "end": "2026-12-10T10:00:00.000Z"},
        {"worker": "N", "part": "none", "outcome": "done", "end": "2026-12-15T14:00:00.000Z"}]


def test_repeat_warning_names_worker_and_outcome():
    w = begin.repeat_warning("p-1", ROWS, NOW)
    assert "Dingus90" in w and "released" in w and "fresh:true" in w


def test_no_warning_when_old_other_or_none():
    assert begin.repeat_warning("p-2", ROWS, NOW) == ""
    assert begin.repeat_warning("p-9", ROWS, NOW) == ""
    assert begin.repeat_warning("none", ROWS, NOW) == ""
    assert begin.repeat_warning("a free text description", ROWS, NOW) == ""
