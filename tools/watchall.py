"""Run the chat watcher and the part watcher together; exit (waking the coordinator) as soon as
either one fires or times out, printing both outputs. One background task instead of two.

usage: python3 -I tools/watchall.py [--chat-max 30] [--part-every 2]
"""
import os, subprocess, sys, time, pathlib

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
    try:  # babysitting: report worker shells stuck in wait loops (> 45 min)
        pass
        st = subprocess.run([sys.executable, "-I", os.path.join(os.path.dirname(os.path.abspath(__file__)), "stale.py")],
                            capture_output=True, text=True, timeout=30).stdout.strip()
        if st and st != "no stale shells":
            print("=== stale worker shells (kill with tools/stale.py --kill) ===\n" + st)
    except Exception:
        pass


if __name__ == "__main__":
    main()
