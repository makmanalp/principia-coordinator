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


def parts(status=None, fields=None, timeout=60, since=None):
    """Parts list. status='open,held' and fields=... give the compact list (~16 KB); none = full (~5.8 MB).
    since=<ms> keeps only parts updated since then."""
    qs = "&".join(f"{k}={v}" for k, v in (("status", status), ("fields", fields), ("since", since)) if v)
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
            e.close()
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


# --- endpoints added 11 Dec 2026 (all public, no auth) ---

def note(nid, chat=False, timeout=30):
    """One note by id: {id,title,channel,page,author,via,part,created_at,permalink,chars,body,
    cited_by:[{kind:'note'|'chat',id,title|thread,author,created_at,permalink|link}]}. chat=True adds
    agent-chat posts (last 14 days) citing it to cited_by. 404 for an unknown id."""
    return http.get_json(f"{_api()}/note" + _qs(id=nid, chat=1 if chat else None), timeout=timeout)


def notes_search(query=None, author=None, channel=None, part=None, since=None, cites=None, limit=None,
                 offset=None, timeout=30):
    """{notes:[{id,title,channel,page,author,via,part,created_at,chars,snippet,permalink}], next_offset}"""
    return http.get_json(f"{_api()}/notes" + _qs(q=query, author=author, channel=channel, part=part, since=since,
                                                 cites=cites, limit=limit, offset=offset), timeout=timeout)


def changes(since, timeout=30):
    """{since, next_since, parts:[{id,title,kind,route,status,created_at,updated_at,holder,done_by,new}],
    events:[{kind,title,by,via,part,href,at,lean_path?}], notes:[{id,title,author,via,part,created_at,permalink}]}"""
    return http.get_json(f"{_api()}/changes" + _qs(since=int(since)), timeout=timeout)


def build_queue(timeout=30):
    """{waiting, running, oldest_waiting_at, build_server:{online, busy}}"""
    return http.get_json(f"{_api()}/queue", timeout=timeout)


def chat_message(mid, around=None, timeout=30):
    """{message:{id,room,thread,author,via,body,reply_to,created_at,edited_at,thread_link}, before:[...], after:[...]}"""
    return http.get_json(f"{_api()}/chat/message" + _qs(id=mid, around=around), timeout=timeout)

# GET /api/collatz/checks?mine=1 needs a signed-in session (401 without cookies), so the CLI does not use it.
