"""Exact finite checks for merge-spectrum.md. Python standard library only.

No asymptotic conclusion or occurrence of a nonreacher is tested here.
"""
from fractions import Fraction
from math import gcd
import json


def v2(n):
    assert n
    n = abs(n)
    return (n & -n).bit_length()-1


def states(x, lim):
    p, word = 0, 0
    data = [(x,p,word)]
    for j in range(lim):
        word += (x % 2) << j
        p += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
        data.append((x,p,word))
    return data


def clock_checks(depth=14):
    # Every n mod 2^depth, grouped by initial bits. Test the affine and
    # conditional laws on all cylinders, with no sampling or floating point.
    N = 2**depth
    paths = [states(n,depth) for n in range(N+1)]
    assert len(set(path[-1][2] for path in paths[:-1])) == N
    shots, moments, active, ahead = [], [], [], []
    for j in range(depth+1):
        size = 2**j
        alive = mass2 = moves = 0
        fused = []
        for r in range(size):
            a,p,_ = paths[r][j]
            b,q,_ = paths[r+1][j]
            h = p-q
            mass2 += h*h
            fused.append((p,a)==(q,b))
            alive += int(not fused[-1])
            moves += ((a-b)&1)
            if j < depth:
                jumps = []
                for n in (r,r+size):
                    dx = paths[n][j+1][1]-paths[n+1][j+1][1]-h
                    jumps.append(dx)
                assert jumps[0]==-jumps[1] and abs(jumps[0])==((a-b)&1)
            for n in range(r,N,size):
                l = n//size
                left = paths[n][j]
                right = paths[n+1][j]
                assert left[:2]==(a+3**p*l,p)
                assert right[:2]==(b+3**q*l,q)
                if h and j < depth:
                    share = (left[0]-right[0]) % 2**(depth-j) == 0
                    assert share == ((paths[n][-1][2] >> j)==(paths[n+1][-1][2] >> j))
            if h:
                v = v2(3**abs(h)-1)
                assert v <= 2+v2(h)
                for t in range(1,depth-j+1):
                    hold = sum((a-b+(3**p-3**q)*l)%2**t==0 for l in range(2**t))
                    assert hold <= 2**min(t,v)
                    ahead.append((j,r,t))
        shots.append(alive)
        moments.append(Fraction(mass2,size))
        active.append(Fraction(moves,size))
    for j in range(depth):
        assert moments[j+1]==moments[j]+active[j]
        assert active[j] <= Fraction(shots[j],2**j)
    return dict(depth=depth, surviving_classes=shots,
                terminal_second_moment=str(moments[-1]), holding_checks=len(ahead))


def mask_checks(b, d):
    N = 2**(b+d)
    paths = [states(i,b+d)[-1][:2] for i in range(N+1)]
    fused = [paths[i]==paths[i+1] for i in range(N)]
    # A sample fixed positive cutoff. Its value is immaterial to the identities.
    weights = [None]*N
    bad = set()
    for r in range(2**b):
        c = sum(fused[r::2**b])
        if c*8 < 2**d:
            bad.add(r)
            weights[r::2**b] = [Fraction(1)]*2**d
        else:
            weights[r::2**b] = [Fraction(int(ok)*2**d,c) for ok in fused[r::2**b]]
        assert sum(weights[r::2**b]) == 2**d
    for i,value in enumerate(weights):
        if not fused[i]:
            assert value==int(i%(2**b) in bad)
    return dict(prefix=b,future=d,bad=len(bad),bound=str(max(weights)))


def arc_checks(Q=48, d=2):
    # The center of any translated band has exact binary order j>b.
    # Check also the separation threshold for all possible denominators.
    count=0
    for b in range(d, Q.bit_length()+d, d):
        for q in range(1,Q+1):
            e=v2(q)
            if not b-d <= e <= b:
                continue
            for j in range(b+1,b+d+1):
                for a in range(1,q+1):
                    if gcd(a,q)!=1:
                        continue
                    for h in range(1,2**j,2):
                        t = (Fraction(a,q)+Fraction(h,2**j)) % 1
                        assert t.denominator == q*2**(j-e)
                        assert v2(t.denominator)==j
                        assert t.denominator <= q*2**(2*d)
                        count += 1
    return dict(Q=Q,band=d,centers=count)


def telescoping():
    # Test the exact witness transfer against all binary assignments.
    for k in range(2**6):
        a,b,c,d,e,f = [(k>>j)&1 for j in range(6)]
        # label of x, 4x, 4x-1=>(9x-1), 9x, 9x+1, 9x+2
        if a==b:
            assert (a!=f) <= (b!=c)+(c!=d)+(d!=e)+(e!=f)
    for t in range(2000):
        x=81*t+2
        assert states(4*x,2)[2][0]==x
        assert states(4*x-1,2)[2][0]==9*x-1
        assert 9*x+2 == 729*t+20
    return 2000


def finite_losses(levels):
    # Each row includes ALL n from 2^j+1 through 2^(j+1).
    # Hitting times are capped. No assumption of convergence is needed.
    best = {1: 0}
    def hit(x,cap):
        path = []
        while x not in best and len(path) < cap:
            path.append(x)
            x = (3*x+1)//2 if x % 2 else x//2
        if x not in best:
            return False
        t = best[x]
        for v in reversed(path):
            t += 1
            best[v] = t
        return t <= cap
    out = []
    for j in levels:
        N = 2**j
        r = j // 2
        size = N >> r
        count = [0]*2**r
        for n in range(N+1,2*N+1):
            loss = hit(n,5*j) and not hit(2*n-1,5*j+1)
            if j<=10:
                parent = [x for x,p,w in states(n,5*j)]
                child = [x for x,p,w in states(2*n-1,5*j+1)]
                assert loss == (1 in parent and 1 not in child)
                if loss:
                    q = states(2*n, j+1)[-1]
                    y = states(2*n-1, j+1)[-1]
                    assert q[:2] != y[:2]
            count[n%(2**r)] += int(loss)
        total = sum(count)
        crossed = sum(u*(size-u) for u in count)
        assert total*size - sum(u*u for u in count)==crossed
        out.append(dict(j=j,r=r,M=size,n=N,losses=total,pairs=crossed,
                        variance=str(Fraction(crossed,N*size))))
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(dict(clock=clock_checks(),
                          masks=[mask_checks(b,3) for b in (3,6,9,11)],
                          arcs=arc_checks(), witness=telescoping(),
                          deadline=finite_losses([4,6,8,10,12,14,16,18])),indent=2))
