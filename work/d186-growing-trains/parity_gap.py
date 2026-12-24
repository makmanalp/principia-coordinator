"""Side item (b): parity word 0^g (1 0^g)^2 of the shortcut map T  <->  gap pattern (>= g+1), (= g+1), (>= g+1).
Exhaustive: all odd starts n < 2^14, first 60 odd visits, g = 1..4.  python3 -I parity_gap.py"""
def run() -> None:
    for g in range(1, 5):
        pat = "0" * g + ("1" + "0" * g) * 2
        both = only_p = only_g = 0
        for n in range(1, 1 << 14, 2):
            par, gaps, pos, m = [], [], [], n
            for _ in range(60):
                pos.append(len(par)); par.append("1"); m = (3 * m + 1) // 2; e = 1
                while m % 2 == 0: par.append("0"); m //= 2; e += 1
                gaps.append(e)
            s = "".join(par)
            hits_p = {i for i in range(len(s) - len(pat)) if s.startswith(pat, i) and i + len(pat) <= pos[-1]}
            # gap pattern at odd-visit index j: gaps[j] >= g+1, gaps[j+1] == g+1, gaps[j+2] >= g+1;
            # the parity word then starts g zeros before the (j+1)-th odd visit
            hits_g = {pos[j + 1] - g for j in range(len(gaps) - 3) if gaps[j] >= g + 1 and gaps[j + 1] == g + 1 and gaps[j + 2] >= g + 1}
            hits_g = {i for i in hits_g if i + len(pat) <= pos[-1]}
            both += len(hits_p & hits_g); only_p += len(hits_p - hits_g); only_g += len(hits_g - hits_p)
        print(f"g={g}: occurrences in both {both}, parity-only {only_p}, gap-only {only_g}")
run()
