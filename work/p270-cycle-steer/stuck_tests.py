"""Stuck-level data on test words and on genuine 3x+5 cycles (control). Stdlib; imports stuck_identity.
Usage: python3 -I stuck_tests.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from stuck_identity import blk, delta, codings


def word_of_cycle(x0: int, c: int) -> str:
    w, x = "", x0
    while True:
        if x % 2:
            w += "1"; x = (3 * x + c) // 2
        else:
            w += "0"; x //= 2
        if x == x0:
            return w


def report(w: str, tag: str) -> None:
    s, k, r = blk(w)
    d = 2**s - 3**k
    print(f"{tag} w={w} S={s} K={k} D={d} g=gcd(R,D)={gcd(r, d)}")
    seen = set()
    for a, b, rot, lens in codings(w):
        if len(set(lens)) < 3 or (a, b) in seen:
            continue
        seen.add((a, b))
        blocks = [a + b * n for n in lens]
        # best cut: start right after the longest block -> normalised N~_A
        best = None
        for c0 in range(len(blocks)):
            bl = blocks[c0:] + blocks[:c0]
            ss = [blk(p)[0] for p in bl]; ks = [blk(p)[1] for p in bl]
            na = sum(2**(sum(ss[1:j + 1])) * 3**sum(ks[j + 1:]) for j in range(len(bl)))
            if best is None or na < best[0]:
                best = (na, bl[0])
        na, p1 = best
        dl = delta(a, b)
        dp = d // gcd(d, dl)
        print(f"   stuck A={a} B={b} lens={sorted(set(lens))} n_A={len(lens)} Delta={dl} "
              f"D'={dp} N~A={na} gcd(D,Delta*N~A)={gcd(d, dl*na)} D/gcd={d//gcd(d, dl*na)} "
              f"log2(|Delta|N~A/D)={(abs(dl)*na//d).bit_length()}")


for w in ["0101010110111", "000100111111"]:
    report(w, "test")
for x0 in (187, 347):
    report(word_of_cycle(x0, 5), f"3x+5 cycle min {x0}")
