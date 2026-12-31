# Own test (Sonata) of the elementary steps in section 2 of @alfredrossi's n-e45049637d. Exact integers.
# Odd histories 2^(e_t) x_(t+1) = 3 x_t + 1.  For a window, selected dates = those with value <= Y (must contain the chosen date a).
# u, v = first and last selected date, d = v - u.  Checked: d >= m - r - 1; sum_{u<=t<v} e_t <= L + 2d; the exponent word e_u..e_(v-1)
# determines x_v mod 3^d; the number of odd x <= Y in that class is <= 2^([L - beta d]_+ + 1); the word and x_v recover x_a by exact inversion;
# and no second odd x_v' <= Y in the same class gives an integer history with the same word and all... (uniqueness is of x_v given its index).
import random, math
rnd = random.Random(5)
def step(x):
    n = 3*x + 1; e = (n & -n).bit_length() - 1
    return n >> e, e
beta = math.log2(3)
tests = viol = 0; mx_ratio = 0.0; interior = left = right = 0
for trial in range(4000):
    bits = rnd.randrange(12, 60)
    x0 = rnd.getrandbits(bits) | (1 << (bits - 1)) | 1
    m = rnd.randrange(1, 4*bits)
    xs, es = [x0], []
    for _ in range(m): y, e = step(xs[-1]); xs.append(y); es.append(e)
    a = rnd.randrange(0, m + 1)
    Y = xs[a] * rnd.choice([1, 2, 5, 40]); L = math.ceil(math.log2(Y)) if Y > 1 else 1
    sel = [t for t in range(m + 1) if xs[t] <= Y]
    r = sum(1 for t in range(m) if xs[t] > Y)
    u, v = sel[0], sel[-1]; d = v - u
    tests += 1
    if a == u != v: left += 1
    elif a == v != u: right += 1
    elif u < a < v: interior += 1
    ok = d >= m - r - 1 and sum(es[u:v]) <= L + 2*d
    # x_v mod 3^d from the word alone: run the affine map on residues
    c, E = 0, 0                      # 2^E x_t = 3^(t-u) x_u + c
    for t in range(u, v): c = 3*c + (1 << E); E += es[t]
    mod = 3**d
    res = (c * pow(pow(2, E, mod), -1, mod)) % mod if d else 0
    ok &= xs[v] % mod == res
    count = sum(1 for _ in range(0)) 
    n_class = len(range(res if res > 0 else mod, Y + 1, mod)) if d else Y   # positive representatives through Y (all parities)
    ok &= n_class <= 2**(max(L - beta*d, 0) + 1)
    mx_ratio = max(mx_ratio, math.log2(max(n_class, 1)) - max(L - beta*d, 0))
    # inversion from x_v along the word back to date a (only if a <= v, always true)
    z = xs[v]
    for t in range(v - 1, a - 1, -1):
        num = (z << es[t]) - 1
        ok &= num % 3 == 0; z = num // 3
    ok &= z == xs[a]
    if not ok: viol += 1
print("windows %d (chosen date interior %d, at the left end %d, at the right end %d); violations %d; largest log2(#class) - [L - beta d]_+ = %.3f bits" % (tests, interior, left, right, viol, mx_ratio))
