"""Run the chat watcher and the part watcher together; exit (waking the coordinator) when either
fires, printing both outputs. One background task instead of two.

Batching (default --batch 300): routine events (new/taken/freed parts of others, thread activity)
are collected for up to BATCH seconds after the first one, re-launching the child watcher that
fired, so the coordinator wakes about every 5 minutes instead of every minute. Urgent events wake
at once: @<user> mentions, expiring holds, human chat, maintainer posts, our own parts (OUR / PICKUP / cites our),
stale shells. --batch 0 restores the old wake-on-anything behavior.

usage: principia watch [--chat-max 30] [--chat-every 1] [--part-every 2] [--batch 300]   (old path: python3 -I tools/watchall.py)
"""
import subprocess, sys, time

from principia import config, paths

URGENT = ("STEER CHANGED", "human chat", "maintainer post", "OUR part", "PICKUP", "cites our", "HOLD EXPIRING")


def self_cmd(*args):
    """Command line that runs this CLI in a child process (works with -I, installed or not)."""
    return [sys.executable, "-I", str(paths.ROOT / "principia.py"), *args]


def is_urgent(text):
    return any(m in text for m in URGENT) or ("@" + config.get().user) in text


def main(argv=None):
    a = sys.argv[1:] if argv is None else argv

    def arg(name, default):
        return a[a.index(name) + 1] if name in a else default

    batch = int(arg("--batch", "300"))
    cmds = {
        "chat": self_cmd("chatwatch", "--every", arg("--chat-every", "1"), "--max", arg("--chat-max", "30")),
        "parts": self_cmd("parts", "watch", "--every", arg("--part-every", "2"), "--max", "1000"),
    }

    def launch(name):
        return subprocess.Popen(cmds[name], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    procs = {n: launch(n) for n in cmds}
    outs = {n: [] for n in cmds}
    first = None
    while True:
        time.sleep(5)
        done = [n for n, p in procs.items() if p.poll() is not None]
        stop = False
        for n in done:
            out = procs[n].communicate(timeout=30)[0].strip()
            # "stopped (other watcher fired)" lines carry no news
            news = "\n".join(l for l in out.splitlines() if "stopped (other watcher fired)" not in l).strip()
            if news:
                outs[n].append(news)
                first = first or time.time()
                if batch <= 0 or is_urgent(news):
                    stop = True
            elif batch <= 0:
                stop = True
            if not stop:
                procs[n] = launch(n)
        if first and time.time() - first >= batch:
            stop = True
        if stop:
            break
    for p in procs.values():
        if p.poll() is None:
            p.terminate()
            try:
                p.communicate(timeout=30)
            except Exception:
                pass
    for name in ("parts", "chat"):
        print("\n".join(outs[name]) if outs[name] else f"[{name}: no output]")
        print()
    try:  # babysitting: report worker shells stuck in wait loops (> 45 min)
        st = subprocess.run(self_cmd("stale"), capture_output=True, text=True, timeout=30).stdout.strip()
        if st and st != "no stale shells":
            print("=== stale worker shells (kill with principia stale --kill) ===\n" + st)
    except Exception:
        pass


if __name__ == "__main__":
    main()
