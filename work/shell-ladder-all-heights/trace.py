from fractions import Fraction as F
def tr(name, p, j, c):
    c = F(c); o = 0; w = ""
    for _ in range(p):
        if c.numerator % 2: c = (3*c+1)/2; o += 1; w += "1"
        else: c /= 2; w += "0"
    i = o - j; b = c - F(3)**i; s = 0; path = [str(b)]; w2 = ""
    while b not in (1, -1):
        if b.numerator % 2: b = (3*b+1)/2; i += 1; w2 += "1"
        else: b /= 2; w2 += "0"
        s += 1; path.append(str(b))
    print(f"{name}: word {w} ({p} steps, {o} odd) -> 3^{o-j} X + {path[0]}; then word {w2}: {' -> '.join(path)}  => 3^{i} X/2^{s} {'+' if b==1 else '-'} 1")
for nm, p, j, c in (("H1 = 2^11(X-1)/3^6 + 244", 11, 6, 244), ("9H1-1 = 2^11(X-1)/3^4 + 2195", 11, 4, 2195),
                    ("H2 = 2^8(X-1)/3^5 - 44", 8, 5, -44), ("9H2-1 = 2^8(X-1)/3^3 - 397", 8, 3, -397),
                    ("H3 = 2^12(X-1)/3^6 - 44", 12, 6, -44), ("9H3-1 = 2^12(X-1)/3^4 - 397", 12, 4, -397)): tr(nm, p, j, c)
