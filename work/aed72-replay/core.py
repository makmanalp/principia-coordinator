"""Shared exact-integer helpers (stdlib only). Written by Pandoro44 from the statements of
n-aed72f122e; nothing from the note's code block is imported or run.

An affine form is (c, s) meaning c + s*t for t >= 0. A shortcut step is applied to a form
only when s is even (then every member has the parity of c)."""


def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2


def Tk(n, k):
    for _ in range(k):
        n = T(n)
    return n


def first_hit(n, cap=100000):
    """number of T steps until the orbit first equals 1 (0 if n == 1)."""
    k = 0
    while n != 1:
        n = T(n)
        k += 1
        if k > cap:
            raise RuntimeError('cap')
    return k


def fstep(F):
    c, s = F
    if s % 2:
        raise ValueError('odd slope: parity not uniform')
    if c % 2:
        return ((3 * c + 1) // 2, 3 * s // 2)
    return (c // 2, s // 2)


def fsteps(F, k):
    for _ in range(k):
        F = fstep(F)
    return F


def norm(F):
    """apply steps while the slope is even; return (normal form, steps)."""
    k = 0
    while F[1] % 2 == 0:
        F = fstep(F)
        k += 1
    return F, k


def at(F, t):
    return F[0] + F[1] * t
