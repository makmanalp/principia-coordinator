import sys
sys.path.insert(0, 'work/rajagopal-w1')
from w1lib import hit, v2, W1_row224

def Tn(x, k):
    for _ in range(k):
        x = (3*x+1)//2 if x & 1 else x//2
    return x

def case1_exact(t):
    a = 812+66*t; n = a-4
    num = 2**(a+1)-68; assert num % 3 == 0
    Y = num//3; RY = 9*Y-1
    out = {}
    for name, v in (('Y', Y), ('R', RY)):
        e = Tn(v, a+1)
        out[name] = [j for j in range(-6, 8) if e == 3**(n-j)-1]
    F = W1_row224(Y)
    return out, (F//(1000*Y) if F else None), Y % 3456, ((Y-20)//4) % 2**19, (F is not None and F < 81000*(2**a-12))

def case1_mod(t):
    a = 812+66*t
    M = 3456*2**21
    Y = ((pow(2, a+1, 3*M) - 68) % (3*M))//3
    Ym = Y % M
    k = Ym//288  # k mod 2^21 only; ok for k%12 (needs 12|... 288*12) -> use M multiple of 3456
    return Ym % 288, (Ym//288) % 12, Ym % 3456, ((Ym-20)//4) % 2**19

print('--- case 1 exact, t = 1,7 mod 9, t<=60')
bad = 0
for t in range(1, 70):
    if t % 9 in (1, 7):
        out, F, y3456, y19, ok = case1_exact(t)
        exp = 532 if t % 9 == 1 else 1684
        print(t, out, 'F', F, y3456, 'expected', exp, y19 == 174752, ok)
print('--- case 1 modular, r>=30, c=5,8')
for c in (5, 8):
    for r in range(30, 42):
        t = 2**r+c
        if t % 9 in (1, 7):
            print('c', c, 'r', r, 't%9', t % 9, case1_mod(t)[1:], 'Y%3456 ok', case1_mod(t)[2], 'v19', case1_mod(t)[3] == 174752)

def case2_exact(t):
    a = 812+66*t; n = a-4
    num = 2**(a+3)-77; assert num % 9 == 0
    Y = num//9; RY = 9*Y-1
    res = {}
    for name, v in (('Y', Y), ('R', RY)):
        e = Tn(v, a+3)
        res[name] = ([j for j in range(-6, 8) if e == 3**(n-j)-1], e == 3**(541+44*t)-7)
    F = W1_row224(Y)
    # also W1 test: Y mod 1152 and (3Y-1) mod 2^23
    return res, F, Y % 1152, (3*Y-1) % 2**23, F is not None and F*1000*Y < 81000*(2**a-12)
print('--- case 2 exact, t = 6 mod 9')
for t in range(6, 70, 9):
    print(t, case2_exact(t))
print('--- case 2 modular r>=30')
for c in (5, 8):
    for r in range(30, 42):
        t = 2**r+c
        if t % 9 == 6:
            a = 812+66*t; M = 288*2**24
            Y = ((pow(2, a+3, 9*M)-77) % (9*M))//9
            print('c', c, 'r', r, Y % 1152, (3*Y-1) % 2**23)
print('--- slope-44 hits')
for c, (j, b, H) in ((5, (3, 7, 33)), (8, (4, 10, 22))):
    print('c', c, 'hit at t=c', hit(541+44*c, 7, j, b, H))
    print('  r=0..60 failures:', [r for r in range(0, 61) if not hit(541+44*(2**r+c), 7, j, b, H)])
for c, (N, m, j, b, H) in ((5, (517, 17, 1, 7, 4)), (8, (517, 17, 0, 10, 16))):
    print('U hit c', c, hit(N+42*c, m, j, b, H), [r for r in range(0, 61) if not hit(N+42*(2**r+c), m, j, b, H)])
print('--- coverage')
for c, S in ((5, {0, 1, 5}), (8, {1, 3, 4})):
    cl = {r % 6 for r in range(6) if (2**r+c) % 9 in ((1, 7, 6))}
    print(c, 'r%6 with t%9 in {1,6,7}:', sorted(cl), 'claimed', sorted(S))
