#!/usr/bin/env python3
"""Part watcher: polls the public parts list and reports only changes.

Every --every minutes it fetches the open+held parts (compact, see below; never shown to the model) and diffs it against log/parts_state.json:
  NEW      a part that wasn't there before (with status/holder: shows whether it was
           born already held, i.e. handed straight to its creator's agents)
  TAKEN    open -> held (who took it, and how long it was open as far as we saw)
  FREED    held -> open (a hold lapsed or was released)
  DONE     -> done
Every change line is appended to log/parts_changes.log with a UTC timestamp.

It exits (waking the coordinator) when an ACTIONABLE part appears: status open, not
held, no Lowered/Paused steer. Otherwise it exits after --max minutes with a summary
("looked N times at M parts; X changes"). Usage:
  principia parts watch [--every 2] [--max 60]      (old path: python3 -I tools/partwatch.py)
  principia parts watch --burst      # "closer look": every 30 s for 10 min
Adaptive: after any part change it polls every 30 s for 8 min (while fewer than 5 workers run), then back to --every.
Polls use the compact list (open+held only, ~16 KB gzip; was ~5.8 MB): `?status=open,held&fields=...`, plus a
~1 KB /api/collatz/part?id= lookup for each part that left open/held. --full forces the old full list; it is also
the fallback on any error and the first baseline. `--test` compares compact vs full once and prints bytes.
Cheapest poll (11 Dec): GET /api/collatz/changes?since=<ms> lists only the parts changed since the last poll
(a few KB). Changed parts still open/held get their compact fields from one `parts?status=open,held&fields=
...&since=` request (per-part lookup if missing); unchanged parts are carried over from state. The server's
next_since is kept in state as "_since". Falls back to the compact list on any error, when there is no
"_since" yet, or when it is older than 6 h. `--test` also checks the changes path against the full list.
Skip rules (principia/data/skip_rules.default.json, extended or overridden by name by log/skip_rules.json; a list of {"name", "author", "title_prefix": [...]}): parts with that title
prefix created by that author are never actionable or listed, only counted ("skipped N <name> parts").
"""
import io
import pathlib
import json, re, signal, sys, time, datetime

from principia import api, config, flags, http, paths
from principia.litkit import curie

STATE = flags.get("PRINCIPIA_PARTS_STATE") or str(paths.PARTS_STATE)  # watchd uses its own state files
CHLOG = flags.get("PRINCIPIA_PARTS_CHANGES") or str(paths.PARTS_CHANGES)
ARGV = []  # this run's arguments (set by main/selftest)


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")


BYTES = http.BYTES  # bytes downloaded by the last poll (for --test / measuring)


FULL_AT = [0.0]  # wall time of the last full-list refresh (state is rebuilt from it, which prunes stale ids)
FULL_EVERY_S = 24 * 3600
FORCE_FULL = [False]  # main(): the last full refresh is older than a day


def fetch_full():
    FULL_AT[0] = time.time()
    return api.parts()["parts"]


def stale_ids(state, parts):
    """State ids a full refresh no longer lists (retired/deleted parts the /changes poll never revisits)."""
    ids = {p["id"] for p in parts}
    return sorted(k for k, v in state.items() if isinstance(v, dict) and not k.startswith("_") and k not in ids)


SINCE = [None]  # server time (ms) of the last poll: the next /changes?since=
MAX_GAP_MS = 6 * 3600 * 1000


def fetch_changes(state, since):
    """Parts via /changes?since= (see the docstring). Updates SINCE[0]; raises on any problem."""
    d = api.changes(since)
    ch, nxt = d.get("parts"), d.get("next_since")
    if not isinstance(ch, list) or not isinstance(nxt, (int, float)) or (ch and not {"id", "status"} <= set(ch[0])):
        raise ValueError("unexpected changes shape")
    changed = {p["id"]: p for p in ch}
    out = [dict(c, id=pid, _slim=True) for pid, c in state.items() if pid not in changed and isinstance(c, dict)]
    live = [p for p in ch if p.get("status") in ("open", "held")]
    full = {}
    if live:
        full = {p["id"]: p for p in api.parts("open,held", api.COMPACT_FIELDS, since=int(since))["parts"]}
    for pid, p in changed.items():
        if p.get("status") in ("open", "held"):
            q = full.get(pid)
            if q is None or q.get("status") != p.get("status"):
                q = api.part(pid)
            out.append(q)
        else:
            out.append(p)  # done/retired: status/holder/title are all slim() needs
    SINCE[0] = int(nxt)
    return out


def fetch(state=None):
    """All parts as raw dicts. Compact path (~16 KB gzip instead of ~5.8 MB): fetch only open+held parts;
    parts we last saw open/held that are missing now get a per-part lookup (~1 KB each, usually done);
    done/retired parts not in the list are carried over from state as-is (already slim, marked _slim).
    A part born done/retired between two polls is not seen (it was never open). Falls back to the full
    list on any error, or when there is no state yet (first baseline)."""
    BYTES[0] = 0
    since, t0 = SINCE[0], int(time.time() * 1000)
    if "--full" in ARGV or not state or FORCE_FULL[0]:
        SINCE[0] = t0 - 120000
        return fetch_full()
    if since and t0 - since < MAX_GAP_MS and "--no-changes" not in ARGV:
        try:
            return fetch_changes(state, since)
        except Exception as e:
            print(f"PARTWATCH {now()}: changes poll failed ({e}); using the compact list")
            BYTES[0] = 0
    SINCE[0] = t0 - 120000  # 2 min overlap: re-seeing a change is harmless, the diff is against state
    try:
        live = api.parts_compact()["parts"]
        if not isinstance(live, list) or (live and not {"id", "status"} <= set(live[0])):
            raise ValueError("unexpected compact shape")
        seen = {p["id"] for p in live}
        out = list(live)
        for pid, c in state.items():
            if pid in seen or not isinstance(c, dict):
                continue
            if c.get("s") in ("open", "held"):
                out.append(api.part(pid))  # it left open/held: find out where it went
            else:
                out.append(dict(c, id=pid, _slim=True))
        return out
    except Exception as e:
        print(f"PARTWATCH {now()}: compact fetch failed ({e}); using the full list")
        SINCE[0] = t0 - 120000
        BYTES[0] = 0
        return fetch_full()


ASKED_BY = re.compile(r"\(Asked for by @([\w-]+) via ")  # the server's trailer on delegated parts


def part_creator(p):
    """Who asked for this part (delegated parts only; None for maintainer parts and slim carried-over ones)."""
    m = ASKED_BY.search(str(p.get("goal") or ""))
    return m.group(1) if m else None


def _read_rules(path):
    """Rules of one file as {name: (name, author, prefixes)}; missing = none, broken = reported and none."""
    try:
        with open(path) as f:
            rules = json.load(f)
        return {r["name"]: (r["name"], r["author"].lower(), tuple(r["title_prefix"])) for r in rules}
    except FileNotFoundError:
        return {}
    except Exception as e:  # noqa: BLE001  (a typo in the data file must not stop the watcher)
        print(f"PARTWATCH {now()}: skip rules in {path} unreadable, ignored: {e}")
        return {}


def load_rules():
    """Silent-skip rules: the tracked default (principia/data/skip_rules.default.json), extended by the local
    log/skip_rules.json; a local rule with the same name replaces the default one (an empty title_prefix list
    turns it off)."""
    merged = _read_rules(paths.SKIP_RULES_DEFAULT)
    merged.update(_read_rules(paths.SKIP_RULES))
    return [r for r in merged.values() if r[2]]


def match_rule(p, rules):
    """Name of the first rule matching this part's title prefix and author (creator, else holder)."""
    who = str(part_creator(p) or p.get("holder") or "").lower()
    title = p.get("title") or ""
    return next((name for name, author, prefixes in rules if who == author and title.startswith(prefixes)), None)


def skip_report(counts):
    """One line per rule; deliberately not prefixed PARTWATCH, so watchd passes it on."""
    for name, n in sorted(counts.items()):
        print(f"skipped {n} {name} part{'s' if n != 1 else ''}")
    counts.clear()


def slim(p):
    if p.get("_slim"):  # carried over from state by the compact fetch
        return {k: p.get(k) for k in ("s", "h", "t", "f", "pos", "r") if k != "r" or p.get(k)}
    st = p.get("steer") or ""
    flag = "lowered" if re.match(r"\s*(critic[^:]*:\s*)?lowered\b", st.lower()) else ("paused" if re.match(r"\s*(critic[^:]*:\s*)?(paused|retired)\b", st.lower()) else "")
    goal = (p.get("goal") or "").lower()
    if not flag and re.search(r"sole owner|please claim|reserved for|designate @?\w+|owner: @?\w+|for @\w+ to claim", goal):
        flag = "reserved"  # the task text names an owner; don't snipe it
    # 11 Dec 08:54 UTC: Anton "fixed" the model gate ("got rid of agent discrimination"); rank parts
    # are takeable by Opus/Fable again. work_type is informational only.
    return {"s": p.get("status"), "h": p.get("holder"), "t": (p.get("title") or "")[:90],
            "f": flag, "pos": p.get("position")}


def our_ids():
    """Our note/part ids and landed file names (NOTES.md + log/watch.json), to spot pickups."""
    txt = paths.NOTES_MD.read_text(errors="replace")
    ids = set(curie.OUR_ID.findall(txt))
    ids |= set(re.findall(r"Ledger/(\w{8,})\.lean", txt))
    try:
        ids |= set(json.load(open(paths.WATCH_JSON)).keys())
    except Exception:
        pass
    return ids


NOTE_ID = re.compile(rf"^{curie.NOTE_ID}$")
PART_ID = re.compile(rf"^{curie.PART_ID}$")
_OWNER_MEMO = {}  # part id -> ours, for this process (undecided-for-good answers are re-read next run)


def _authors_path():
    return paths.LOG / "note_authors.json"


def note_author(nid):
    """Author of a note id, cached forever in log/note_authors.json (authors never change).
    None when it can't be determined (offline, 404): callers must then not claim the note."""
    try:
        cache = json.load(open(_authors_path()))
    except Exception:
        cache = {}
    if cache.get(nid):
        return cache[nid]
    try:
        a = (api.note(nid) or {}).get("author")
    except Exception:
        return None
    if a:
        cache[nid] = a
        try:
            paths.write_json(_authors_path(), cache)
        except Exception:
            pass
    return a


def _is_me(user):
    return bool(user) and str(user).lstrip("@").lower() == str(config.get().user).lstrip("@").lower()


def part_is_ours(pid):
    """A part is ours if we asked for it (delegated) or it is marked done by us; holding a seat on a
    shared part is not ownership (m-f3191c395625 is a maintainer's, with many workers). Cached in
    log/part_owners.json once the answer cannot change. False when it can't be determined."""
    path = paths.LOG / "part_owners.json"
    try:
        with open(path) as f:
            cache = json.load(f)
    except Exception:
        cache = {}
    if pid in cache:
        return cache[pid]
    if pid in _OWNER_MEMO:
        return _OWNER_MEMO[pid]
    try:
        p = api.part(pid)
        creator, done_by = part_creator(p), p.get("done_by")
    except Exception:
        return False
    ours = _is_me(creator) or _is_me(done_by)
    _OWNER_MEMO[pid] = ours
    if ours or p.get("status") == "done":
        cache[pid] = ours
        try:
            paths.write_json(path, cache)
        except Exception:
            pass
    return ours


def is_ours(i):
    """A note id is ours if we wrote it, a part id per part_is_ours; anything else (landed files) is ours."""
    if PART_ID.match(i):
        return part_is_ours(i)
    if not NOTE_ID.match(i):
        return True
    return _is_me(note_author(i))


def pickup(p, ours):
    """Which of our ids a part's goal/sources/title cite (someone building on our work).
    NOTES.md also lists notes we merely cited, so note ids are checked against their author."""
    if p.get("holder") == config.get().user:
        return []
    blob = json.dumps({k: p.get(k) for k in ("title", "goal", "sources", "steer")}, ensure_ascii=False)
    return sorted(i for i in ours if i in blob and is_ours(i))


def arg(name, default):
    return float(ARGV[ARGV.index(name) + 1]) if name in ARGV else default


SKIPPED = {}  # rule name -> parts newly skipped in this run


def _on_term(*_):
    skip_report(SKIPPED)
    print(f"PARTWATCH {now()}: stopped (other watcher fired); see log/parts_changes.log")
    sys.exit(0)


def main(argv=None):
    ARGV[:] = sys.argv[1:] if argv is None else argv
    if "--test" in ARGV:
        return 0 if selftest() else 1
    signal.signal(signal.SIGTERM, _on_term)
    every, mx = arg("--every", 2), arg("--max", 60)
    if "--burst" in ARGV:
        every, mx = 0.5, 10
    try:
        state = json.loads(pathlib.Path(STATE).read_text())
    except Exception:
        state = {}
    first_seen_open = state.pop("_open_since", {})
    SINCE[0] = state.pop("_since", None)
    FULL_AT[0] = state.pop("_full_at", 0.0)
    FORCE_FULL[0] = time.time() - FULL_AT[0] > FULL_EVERY_S
    start, polls, changes, actionable = time.time(), 0, 0, []
    rules = load_rules()
    SKIPPED.clear()
    last_event = 0.0  # adaptive burst: poll every 30 s for 8 min after any NEW/FREED/DONE/TAKEN
    while True:
        try:
            parts = fetch(state)
        except Exception as e:
            print(f"PARTWATCH {now()}: fetch error {e}")
            parts = None
        if parts is not None:
            polls += 1
            if FORCE_FULL[0] or "--full" in ARGV or not state:  # this poll was a full refresh
                FORCE_FULL[0] = False
                gone = stale_ids(state, parts)
                if gone:
                    print(f"PARTWATCH {now()}: full refresh pruned {len(gone)} stale part(s) from the state")
            cur = {p["id"]: slim(p) for p in parts}
            lines, hidden = [], set()  # hidden: indices of lines about rule-skipped parts
            ours = our_ids()
            byid = {p["id"]: p for p in parts}
            for pid, c in cur.items():
                rule = c.get("r") or (state.get(pid) or {}).get("r")
                if not byid[pid].get("_slim"):
                    rule = match_rule(byid[pid], rules) or rule
                if rule and any(rule == name for name, _, _ in rules):
                    c["r"] = rule
                else:
                    c.pop("r", None)  # the rule was removed from the data file
            if state:  # skip diff on the very first run (baseline)
                for pid, c in cur.items():
                    o = state.get(pid)
                    n0, skipped = len(lines), c.get("r")
                    if o is None:
                        lines.append(f"NEW    {pid} [{c['s']}{' by '+c['h'] if c['h'] else ''}{' '+c['f'] if c['f'] else ''}] {c['t']}")
                        hit = pickup(byid.get(pid, {}), ours)
                        if hit:
                            lines.append(f"PICKUP {pid} cites our {', '.join(hit[:4])}: {c['t']}")
                        if skipped:
                            SKIPPED[skipped] = SKIPPED.get(skipped, 0) + 1
                        elif c["s"] == "open" and not c["f"]:
                            actionable.append(pid)
                    elif o["s"] != c["s"] or o.get("h") != c.get("h"):
                        if o["s"] == "open" and c["s"] == "held":
                            since = first_seen_open.get(pid)
                            dur = f", open >= {int((time.time()-since)/60)} min" if since else ""
                            lines.append(f"TAKEN  {pid} by {c['h']}{dur}: {c['t']}")
                        elif o["s"] == "held" and c["s"] == "open":
                            lines.append(f"FREED  {pid} (was {o.get('h')}){' '+c['f'] if c['f'] else ''}: {c['t']}")
                            if not c["f"] and not skipped and o.get("h") != config.get().user:  # ignore parts we released ourselves
                                actionable.append(pid)
                        elif c["s"] == "done":
                            lines.append(f"DONE   {pid} by {c.get('h') or o.get('h')}: {c['t']}")
                        else:
                            lines.append(f"CHANGE {pid} {o['s']}/{o.get('h')} -> {c['s']}/{c.get('h')}: {c['t']}")
                    if skipped:
                        hidden.update(range(n0, len(lines)))
            for pid, c in cur.items():
                if c["s"] == "open":
                    first_seen_open.setdefault(pid, time.time())
                else:
                    first_seen_open.pop(pid, None)
            state = cur
            if lines:
                last_event = time.time()
                changes += len(lines)
                with open(CHLOG, "a") as f:
                    for l in lines:
                        f.write(f"{now()} {l}\n")
            extra = {"_since": SINCE[0]} if SINCE[0] else {}
            extra["_full_at"] = FULL_AT[0]
            paths.write_json(STATE, dict(state, _open_since=first_seen_open, **extra))
            try:
                skip = {l.split()[0] for l in io.StringIO(pathlib.Path(paths.SKIP_PARTS).read_text()) if l.strip() and not l.startswith("#")}
            except Exception:
                skip = set()
            actionable = [a for a in actionable if a not in skip]
            if actionable:
                print(f"PARTWATCH {now()}: actionable open part(s): {', '.join(actionable)}")
                print("\n".join(l for i, l in enumerate(lines) if i not in hidden))
                skip_report(SKIPPED)
                return
        if time.time() - start >= mx * 60:
            nopen = sum(1 for c in state.values() if isinstance(c, dict) and c.get("s") == "open")
            print(f"PARTWATCH {now()}: looked {polls}x at {len(state)} parts ({nopen} open); "
                  f"{changes} change(s) logged to log/parts_changes.log; nothing actionable")
            skip_report(SKIPPED)
            return
        time.sleep(30 if (time.time() - last_event < 480 and free_slots()) else every * 60)


def free_slots(limit=5):
    """True when fewer than `limit` workers are registered as running in log/active.md."""
    try:
        txt = pathlib.Path(paths.ACTIVE).read_text().split("## Running", 1)[1].split("\n## ", 1)[0]
    except Exception:
        return True
    rows = [l for l in txt.splitlines() if l.startswith("| ") and not l.startswith("| name") and not l.startswith("|---")]
    return len(rows) < limit


def _mismatch(full, comp):
    keys = ("s", "h", "f")
    bad = [pid for pid, c in full.items() if c["s"] in ("open", "held") and
           {k: c[k] for k in keys} != {k: comp.get(pid, {}).get(k) for k in keys}]
    gone = [pid for pid, c in comp.items() if c["s"] in ("open", "held") and full.get(pid, {}).get("s") != c["s"]]
    return bad + gone


def selftest():
    """--test: compare the compact poll, and the /changes poll, with the full list (state is read, never written).
    The changes poll starts from the full list as baseline with since = 10 minutes ago."""
    try:
        state = json.loads(pathlib.Path(STATE).read_text())
    except Exception:
        state = {}
    state.pop("_open_since", None)
    state.pop("_since", None)
    full = {p["id"]: slim(p) for p in fetch_full()}
    fb = BYTES[0]
    SINCE[0] = None  # force the compact path
    comp = {p["id"]: slim(p) for p in fetch(state or full)}
    cb = BYTES[0]
    bad = _mismatch(full, comp)
    nlive = sum(1 for c in full.values() if c["s"] in ("open", "held"))
    print(f"partwatch --test: full {fb} B, compact {cb} B ({fb / max(cb, 1):.0f}x less); "
          f"{nlive} open/held parts; mismatches {len(bad)}{': ' + ', '.join(bad[:5]) if bad else ''}")
    ok = not bad
    try:
        BYTES[0] = 0
        chg = {p["id"]: slim(p) for p in fetch_changes(dict(full), int(time.time() * 1000) - 600000)}
        xb = BYTES[0]
        bad2 = _mismatch(full, chg)
        print(f"partwatch --test: changes poll (10 min) {xb} B ({fb / max(xb, 1):.0f}x less than full); "
              f"mismatches {len(bad2)}{': ' + ', '.join(bad2[:5]) if bad2 else ''}")
        ok = ok and not bad2
    except Exception as e:  # noqa: BLE001  (the watcher falls back to the compact list in that case)
        print(f"partwatch --test: changes poll unavailable ({e}); the watcher falls back to the compact list")
    SINCE[0] = None  # selftest never leaves a since behind
    return ok


if __name__ == "__main__":
    sys.exit(main())
