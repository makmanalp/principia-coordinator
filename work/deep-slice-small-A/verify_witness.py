# Independent exact check of witnesses: python3 -I verify_witness.py E z [E z ...]
# Claim: no m with m = 67 mod 243, m = -1 mod 2^E, 2m <= 1769481*z (i.e. m <= 4.5K z, K = 196609)
# has z on its shortcut orbit (T(n) = n/2 or (3n+1)/2).  Checks every such m by running its orbit to 1.
import sys
K = 196609
def check(E, z):
    assert z % 3 != 0 and z > 2
    mod = 243 * 2**E
    tr = next(x for x in range(67, 67 + mod, 243) if (x + 1) % 2**E == 0)
    n = 0; hits = []
    m = tr
    while 2*m <= 9*K*z:
        x = m; n += 1
        while x != 1:
            x = (3*x + 1)//2 if x & 1 else x//2
            if x == z: hits.append(m); break
        m += mod
    return tr, mod, n, hits
a = sys.argv[1:]
for i in range(0, len(a), 2):
    E, z = int(a[i]), int(a[i+1])
    tr, mod, n, hits = check(E, z)
    print("E=%d A=%d z=%d slice %d mod %d: %d members m <= 4.5K z checked, preimages of z among them: %d %s"
          % (E, E-2, z, tr, mod, n, len(hits), "WITNESS" if not hits else hits[:3]))
