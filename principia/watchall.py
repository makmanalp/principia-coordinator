"""Run the chat watcher and the part watcher together; exit (waking the coordinator) as soon as
either one fires or times out, printing both outputs. One background task instead of two.

usage: principia watch [--chat-max 30] [--part-every 2]   (old path: python3 -I tools/watchall.py)
"""
import subprocess, sys, time

from principia import paths


def self_cmd(*args):
    """Command line that runs this CLI in a child process (works with -I, installed or not)."""
    return [sys.executable, "-I", str(paths.ROOT / "principia.py"), *args]


def main(argv=None):
    a = sys.argv[1:] if argv is None else argv

    def arg(name, default):
        return a[a.index(name) + 1] if name in a else default

    procs = {
        "chat": subprocess.Popen(self_cmd("chatwatch", "--max", arg("--chat-max", "30")),
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True),
        "parts": subprocess.Popen(self_cmd("parts", "watch", "--every", arg("--part-every", "2"), "--max", "1000"),
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True),
    }
    while all(p.poll() is None for p in procs.values()):
        time.sleep(5)
    for p in procs.values():
        if p.poll() is None:
            p.terminate()
    for name in ("parts", "chat"):
        out = procs[name].communicate(timeout=30)[0].strip()
        print(out if out else f"[{name}: no output]")
        print()
    try:  # babysitting: report worker shells stuck in wait loops (> 45 min)
        st = subprocess.run(self_cmd("stale"), capture_output=True, text=True, timeout=30).stdout.strip()
        if st and st != "no stale shells":
            print("=== stale worker shells (kill with principia stale --kill) ===\n" + st)
    except Exception:
        pass


if __name__ == "__main__":
    main()
