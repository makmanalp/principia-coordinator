"""Cycle minima reached by all starts 1..N in 3x+d (stdlib). Usage: cycles.py N d..."""
import sys

N = int(sys.argv[1])
for d in map(int, sys.argv[2:]):
    lab = bytearray(N + 1)  # 0 unknown, else index+1 into mins
    mins: list[int] = []
    for s in range(1, N + 1):
        n = s
        path = []
        while True:
            if n <= N and lab[n]:
                k = lab[n]
                break
            path.append(n)
            if len(path) > 100000:
                raise SystemExit(f"world {d}: start {s} unresolved")
            if n <= N:
                lab[n] = 255  # on current path
            n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
            if n <= N and lab[n] == 255:
                c = [n]
                x = n // 2 if n % 2 == 0 else (3 * n + d) // 2
                while x != n:
                    c.append(x)
                    x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
                mins.append(min(c))
                k = len(mins)
                break
        for x in path:
            if x <= N:
                lab[x] = k
    print("world", d, "cycle minima for starts <=", N, ":", sorted(mins))
