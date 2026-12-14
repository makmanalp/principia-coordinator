# Own exact replay of the two ray-29 links of n-f7f5bd8a21 (Dingus55). Stdlib only.
import random
A0, S0 = 5004055690642, 2972033482752
def T(x): return (3*x+1)//2 if x & 1 else x//2
def sym(A, S, n):
    """T^n on the class {A+S*s}: returns (A',S',odd count); every parity must be forced."""
    odd = 0
    for _ in range(n):
        assert S % 2 == 0, "parity not forced"
        if A & 1: A, S, odd = (3*A+1)//2, 3*S//2, odd+1
        else:     A, S = A//2, S//2
    return A, S, odd
v2 = lambda n: (n & -n).bit_length()-1
print("stride = 2^%d * %d ; 3^11 = %d" % (v2(S0), S0 >> v2(S0), 3**11))
A, S, o = sym(A0, S0, 24)
print("24 steps: odd count", o, "endpoint", A, "+", S, "t ; S==3^25:", S == 3**25, "A==1426592066453:", A == 1426592066453)
def check(r, bits, n1, n2, num, den, name):
    M = 1 << bits
    # t = r + M s ; t' = (num[0] t + num[1]) / den
    assert (num[0]*r + num[1]) % den == 0 and (num[0]*M) % den == 0
    r2, M2 = (num[0]*r + num[1])//den, num[0]*M//den
    L = sym(A0 + S0*r, S0*M, n1); R = sym(A0 + S0*r2, S0*M2, n2)
    print(name, "symbolic identity:", L[:2] == R[:2], "| odd counts total", L[2], R[2], "| after the common 24:", L[2]-14, R[2]-14,
          "| slope 3^%d" % (len(str(L[1])) and round(__import__('math').log(L[1], 3))), "exact power of 3:", L[1] == 3**round(__import__('math').log(L[1], 3)))
    # forced-parity budget: v2 of the two strides
    print("   forced parities available: left", v2(S0*M), "(used %d)" % n1, " right", v2(S0*M2), "(used %d)" % n2)
    rnd = random.Random(29); ok = 0
    for _ in range(2000):
        t = r + M*rnd.randrange(0, 1 << rnd.choice([1, 8, 40, 200]))
        x = A0 + S0*t; y = A0 + S0*((num[0]*t + num[1])//den)
        for _ in range(n1): x = T(x)
        for _ in range(n2): y = T(y)
        ok += (x == y)
    print("   direct iteration on 2000 random members of the class:", ok, "/ 2000")
    # negative controls: neighbouring residues, and uniqueness of the class among samples
    bad = 0
    for dlt in list(range(1, 200)) + [1 << i for i in range(8, bits)]:
        t = r + dlt
        if (num[0]*t + num[1]) % den: continue
        x = A0 + S0*t; y = A0 + S0*((num[0]*t + num[1])//den)
        for _ in range(n1): x = T(x)
        for _ in range(n2): y = T(y)
        bad += (x == y)
    print("   negative control (residue shifted by 1..199 and by 2^i, i<%d): identities holding = %d" % (bits, bad))
check(415115860169627662318560, 79, 103, 102, (3, 2), 2, "link v=1 (mod 2^79): T^103 B(t) = T^102 B((3t+2)/2)")
check(2755786921419282525721844, 83, 107, 105, (3, 0), 4, "link v=2 (mod 2^83): T^107 B(t) = T^105 B(3t/4)")
# section 4 local facts
print("8k+4, 8k+5 equal third iterates:", all(T(T(T(8*k+4))) == T(T(T(8*k+5))) for k in range(10**4)))
ok = True
for x in range(1, 20000):
    for r in range(3, 400, 2):
        if r % 4 == 1 and x % 4 == 1: ok &= (T(T(x+r)) - T(T(x)) == (3*r+1)//4)
        if r % 4 == 3 and x % 4 == 2: ok &= (T(T(x+r)) - T(T(x)) == (3*r-1)//4)
print("offset rules r->(3r+1)/4 [r=1 mod 4, x=1 mod 4], r->(3r-1)/4 [r=3 mod 4, x=2 mod 4]:", ok)
# world 3x+5: the same two-step blocks give (3r+5)/4, (3r-5)/4 and never reach 0 from r not divisible by 5
T5 = lambda x: (3*x+5)//2 if x & 1 else x//2
print("world 5: 8k+4, 8k+5 equal third iterates:", all(T5(T5(T5(8*k+4))) == T5(T5(T5(8*k+5))) for k in range(100)))
