"""H by renewal with parking (float masses; exactness of the chain itself checked in h_ref.py).

H = lim_t E g_t = 1 + E[#departures from grade 0] (g is a martingale at grade >= 1 and at even c; a
departure from (0, odd c) raises g by exactly 1). Phase 1: run from the start, absorb at merge (0,0),
park at grade G. Phase 2: from the parked law, run with ceiling G+DELTA until return to grade 0
(conditioned on returning): return law lam. Phase 3: from lam, departures D3 and parked mass P3.
Assuming parked mass returns with law lam (mixing of c/3^g at high grade), Nbar = D3/(1-P3) and
H = 1 + D1 + P1*Nbar. Convergence is checked by varying G and DELTA."""
import sys
from collections import defaultdict

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from h_ref import step  # noqa: E402


EPS = 1e-14
DROPPED = [0.0]


def run(start: dict, r: int, G: int, mode: str, ceil: int = 0, tol: float = 1e-11, tmax: int = 100000):
    """mode 'dep': absorb merge, park at grade G, count departures. Returns (D, parked_mass, parked_law).
    mode 'ret': start at grade >= 1, stop on reaching grade 0 (return law), kill at grade ceil."""
    st = dict(start)
    D = 0.0
    parked: dict = defaultdict(float)
    ret: dict = defaultdict(float)
    killed = 0.0
    t = 0
    while st and t < tmax:
        t += 1
        nx: dict = defaultdict(float)
        alive = 0.0
        for (g, c), m in st.items():
            if mode == "dep" and g == 0 and c & 1:
                D += m
            for b in (0, 1):
                s2 = step(g, c, b, r)
                mm = m / 2
                if s2 == (0, 0) and mode == "dep":
                    continue
                if mode == "dep" and s2[0] >= G:
                    parked[s2] += mm
                    continue
                if mode == "ret":
                    if s2[0] == 0:
                        ret[s2] += mm
                        continue
                    if s2[0] >= ceil:
                        killed += mm
                        continue
                nx[s2] += mm
                alive += mm
        st = {}
        for s2, mm in nx.items():
            if mm < EPS:
                DROPPED[0] += mm
                alive -= mm
            else:
                st[s2] = mm
        if alive < tol:
            break
    if mode == "dep":
        return D, sum(parked.values()), parked, t
    return ret, killed, t


def H_est(r: int, G: int, DELTA: int) -> tuple[float, dict]:
    D1, P1, park, t1 = run({(1, r): 1.0}, r, G, "dep")
    Z = sum(park.values())
    mu = {s: m / Z for s, m in park.items()}
    ret, killed, t2 = run(mu, r, G, "ret", ceil=G + DELTA)
    R = sum(ret.values())
    lam = {s: m / R for s, m in ret.items()}
    D3 = P3 = 0.0
    # lam is on grade-0 states; merged (0,0) contributes nothing
    lam_nz = {s: m for s, m in lam.items() if s != (0, 0)}
    if lam_nz:
        D3, P3, _, t3 = run(lam_nz, r, G, "dep")
    Nbar = D3 / (1 - P3)
    H = 1 + D1 + P1 * Nbar
    info = dict(D1=D1, P1=P1, D3=D3, P3=P3, merge_at_return=lam.get((0, 0), 0.0), killed=killed,
                nstates_mu=len(mu), nret=len(lam), t1=t1, t2=t2)
    return H, info


if __name__ == "__main__":
    r = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    for G in [int(a) for a in sys.argv[2].split(",")] if len(sys.argv) > 2 else (4, 6, 8):
        for DELTA in (2, 4):
            H, info = H_est(r, G, DELTA)
            print(f"r={r} G={G} DELTA={DELTA} H={H:.8f} dropped={DROPPED[0]:.2e} " + " ".join(
                f"{k}={v:.6g}" if isinstance(v, float) else f"{k}={v}" for k, v in info.items()), flush=True)
