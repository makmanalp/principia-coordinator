import sys, json, heapq, time, importlib.util
spec = importlib.util.spec_from_file_location("tree", "treelib.py")
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
def close_bf(J, r, V, cap):
    A = J + 3 + V; B0 = 20 + (1 << (J+2)) * r
    L = T.run(B0, A); L = (L[0], L[1] + 2)
    U = T.run(9*B0-1, A); U = (U[0], U[1] + 4)
    if L == U: return [], 0
    par = {L: None, U: None}; side = {L: 0, U: 1}
    hp = [[L], [U]]
    n = 0
    while hp[0] or hp[1]:
        s = n % 2
        if not hp[s]: s = 1 - s
        root = heapq.heappop(hp[s]); n += 1
        if n > cap: return None, n
        for (al, a, b, sd, other) in T.helpers(root[0], root[1], B0, A):
            if other in par:
                if side[other] != s:
                    def path(x):
                        p = []
                        while par[x] is not None:
                            x, h = par[x]; p.append(h)
                        return p
                    p1 = path(root); p2 = path(other)
                    return ((p1[::-1] + [(al, a, b)] + p2) if s == 0 else (p2[::-1] + [(al, a, b)] + p1)), n
                continue
            par[other] = (root, (al, a, b)); side[other] = s
            heapq.heappush(hp[s], other)
    return None, -n
if __name__ == "__main__":
    d = json.load(open(sys.argv[1])); J = d["J"]; V = d["V_next"]; cap = int(sys.argv[2]); N = int(sys.argv[3])
    import random; random.seed(1)
    sample = random.sample(d["open_next"], min(N, len(d["open_next"])))
    t = time.time(); c1 = sum(1 for r in sample if T.close(J, r, V, cap)[0] is not None); t1 = time.time() - t
    t = time.time(); res = [close_bf(J, r, V, cap) for r in sample]; t2 = time.time() - t
    print("V", V, "sample", len(sample), "BFS closed", c1, "%.0fs" % t1, "| best-first closed", sum(1 for x in res if x[0] is not None), "exhausted", sum(1 for x in res if x[0] is None and x[1] < 0), "%.0fs" % t2)
