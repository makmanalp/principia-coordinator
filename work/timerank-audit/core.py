"""Own exact-integer helpers (Pandoro49). Written from the prose of n-587ae2061b / n-2fa50d21bb;
none of the notes' code is imported or run."""
def T(n): return n//2 if n % 2 == 0 else (3*n+1)//2

def adv(A, B, steps):
    """Advance the affine family A+B*t (t>=0 integer) by `steps` shortcut steps.
    Requires B even before every step (parity of A+Bt constant in t).
    Returns (A', B', odd_count, min_constant_seen_after_step0..steps)."""
    odd = 0; mins = A
    for _ in range(steps):
        if B % 2: raise ValueError('odd slope: parity not fixed')
        if A % 2: odd += 1; A, B = (3*A+1)//2, 3*B//2
        else: A, B = A//2, B//2
        mins = min(mins, A)
    return A, B, odd, mins

def v2(n):
    return (n & -n).bit_length()-1

def orbit_to_one(n, cap=100000):
    """(steps to first 1, odd steps before first 1) or None if cap hit."""
    h = o = 0
    while n != 1:
        if n % 2: o += 1
        n = T(n); h += 1
        if h > cap: return None
    return h, o

def phi(x): return 1 if (x % 4 != 0 or x % 64 == 40) else 0
