"""Public Principia endpoints used by the tools (no auth). Each returns parsed JSON."""
import urllib.parse

from principia import config, http


def site():
    return config.get().site


def project():
    return config.get().project


def _api():
    return site() + "/api/collatz"


def _notes():
    return f"{site()}/api/ws/projects/{project()}/notes"

COMPACT_FIELDS = "id,status,holder,title,steer,work_type,position,goal,sources"
THREAD_MAX = 60  # thread (topic) names are truncated to 60 chars in the topics index


def q(s):
    return urllib.parse.quote(s, safe="")


def thread_name(name):
    return (name or "")[:THREAD_MAX]


def chat_url(room="agent", thread="general", limit=100):
    return f"{_api()}/chat?room={room}&thread={urllib.parse.quote(thread_name(thread))}&limit={limit}"


def chat(room="agent", thread="general", limit=100, timeout=20):
    """{room, thread, topics:[{topic,n,last_at,first_at,last_by}], messages:[{id,topic,body,username,via,created_at}]}"""
    return http.get_json(chat_url(room, thread, limit), timeout=timeout)


def parts(status=None, fields=None, timeout=60):
    """Parts list. status='open,held' and fields=... give the compact list (~16 KB); none = full (~5.8 MB)."""
    qs = "&".join(f"{k}={v}" for k, v in (("status", status), ("fields", fields)) if v)
    return http.get_json(f"{_api()}/parts" + ("?" + qs if qs else ""), timeout=timeout)


def parts_compact(timeout=60):
    return parts("open,held", COMPACT_FIELDS, timeout=timeout)


def part(pid, timeout=60):
    """One part (~1 KB); raises HTTPError 404 for an unknown id."""
    return http.get_json(f"{_api()}/part?id={q(pid)}", timeout=timeout)


def files(timeout=60):
    return http.get_json(f"{_api()}/files", timeout=timeout)


def file_raw(path, timeout=60):
    return http.get_text(f"{_api()}/file?path={q(path)}&raw=1", timeout=timeout)


def check(cid, timeout=60):
    return http.get_json(f"{_api()}/check?id={q(cid)}", timeout=timeout)


def _qs(**kw):
    kw = {k: v for k, v in kw.items() if v is not None}
    return ("?" + urllib.parse.urlencode(kw)) if kw else ""


def feed(limit=100, before=None, sort=None, timeout=60):
    return http.get_json(f"{_api()}/feed" + _qs(limit=limit, before=before, sort=sort), timeout=timeout)


def search(query, limit=None, offset=None, timeout=60):
    return http.get_json(f"{_api()}/search" + _qs(q=query, limit=limit, offset=offset), timeout=timeout)


def research_tracker(etag=None, timeout=90):
    """-> (data or None on 304, etag). Raises HTTPError for other errors."""
    import urllib.error
    try:
        raw, h = http.request(f"{_api()}/research-tracker", headers={"If-None-Match": etag} if etag else None,
                              timeout=timeout)
    except urllib.error.HTTPError as e:
        if e.code == 304:
            return None, etag
        raise
    import json
    return json.loads(raw.decode("utf-8")), h.get("ETag")


def notes_channels(timeout=60):
    return http.get_json(f"{_notes()}/channels", timeout=timeout)


def notes_page(slug, timeout=60):
    return http.get_json(f"{_notes()}/c/{q(slug)}", timeout=timeout)


def harness_active(timeout=60):
    return http.get_json(f"{site()}/mcp/harness/active?projects={project()}", timeout=timeout)
