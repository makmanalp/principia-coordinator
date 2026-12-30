"""Coda's independent replay of the finite cover in alfredrossi n-489b2a2349, written from its instructions.
Two-point affine test at k=1,2 for m = r + k*D0, r = 3 mod 4. Letters: O (odd -> (3x+1)/2), E (even -> x/2), D (x -> 2x),
I (x = 2 mod 3 -> (2x-1)/3), H (odd x <= 2m -> 2x+1), u (3b -> 5b), v (5b -> 3b) with 27 b <= 25 m."""
D0 = 207360
WORDS = """I v
Ov
DII DIv uII
HvOE OOEE uOEE
HuIIv OOEOE OOOEE uDIIv uOEOE
HDIIIv OHvOEE uIuOEE
OOOOEEI
DIHuOEEE
HDIIuOEEI HuDIIvOEE HuOEOOEEE OHvOEOEOE OHvOEOOEE uIDIHvOEE uOEOOOEEI
HDIDIIvOEE
uOEHuOEOEEI
ODDIvOOEOEEE ODDIvOOEOEEI uOEHuDIIvOEE uuuOEOOEOEEI
uOEOOOOEEIHvv
uOEHuOEOOEEIHvv uOEOOOOOEEIDIII
uOEHuOEOOOEEIHvvv
HDIvHDIIIuOEOEOEOEE
uOEHuOEOOOOEEIDIIIuOEOEHvvv""".split()
assert len(WORDS) == 38, len(WORDS)
def run(word, r):
    m1 = r + D0                      # m at k=1; slope of m in k is D0
    x1, x2 = m1, r + 2 * D0
    for c in word:
        if c == 'O':
            if x1 % 2 == 0 or x2 % 2 == 0: return False
            x1, x2 = (3 * x1 + 1) // 2, (3 * x2 + 1) // 2
        elif c == 'E':
            if x1 % 2 or x2 % 2: return False
            x1, x2 = x1 // 2, x2 // 2
        elif c == 'D':
            x1, x2 = 2 * x1, 2 * x2
        elif c == 'I':
            if x1 % 3 != 2 or x2 % 3 != 2: return False
            x1, x2 = (2 * x1 - 1) // 3, (2 * x2 - 1) // 3
        elif c == 'H':
            if x1 % 2 == 0 or x2 % 2 == 0: return False
            if not (x1 <= 2 * m1 and x2 - x1 <= 2 * D0): return False
            x1, x2 = 2 * x1 + 1, 2 * x2 + 1
        elif c in 'uv':
            q = 3 if c == 'u' else 5
            if x1 % q or x2 % q: return False
            b1, b2 = x1 // q, x2 // q
            if not (27 * b1 <= 25 * m1 and 27 * (b2 - b1) <= 25 * D0): return False
            p = 5 if c == 'u' else 3
            x1, x2 = p * b1, p * b2
        if x1 <= 0 or x2 <= 0: return False
    return x1 < m1 and x2 - x1 <= D0
covered, uncovered, use = 0, [], {}
for r in range(3, D0, 4):
    for w in WORDS:
        if run(w, r):
            covered += 1; use[w] = use.get(w, 0) + 1; break
    else:
        uncovered.append(r)
print("residues r = 3 mod 4 below D0:", len(range(3, D0, 4)), " covered:", covered, " uncovered:", len(uncovered), uncovered[:5])
print("words used:", len(use), "of 38")
