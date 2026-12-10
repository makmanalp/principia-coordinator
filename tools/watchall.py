"""Run the chat watcher and the part watcher together; exit (waking the coordinator) as soon as
either one fires or times out, printing both outputs. One background task instead of two.

usage: python3 -I tools/watchall.py [--chat-max 30] [--part-every 2]
"""
import subprocess, sys, time, pathlib

T = pathlib.Path(__file__).resolve().parent


def arg(name, default):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


def main():
    procs = {
        "chat": subprocess.Popen([sys.executable, "-I", str(T / "watch.py"), "--max", arg("--chat-max", "30")],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True),
        "parts": subprocess.Popen([sys.executable, "-I", str(T / "partwatch.py"), "--every", arg("--part-every", "2"),
                                   "--max", "1000"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True),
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


if __name__ == "__main__":
    main()
