"""Write TwoLevelKLambda5Base/Ser1-3/Logs .lean from the templates (series chunks computed here)."""
import sys

sys.set_int_max_str_digits(0)
D = 21200
P = 10**D
N2, N3 = 70425, 44433
CH2 = [(0, 10000), (10000, 10000), (20000, 10000), (30000, 10000), (40000, 10000), (50000, 10000),
       (60000, 10425)]
CH3 = [(0, 10000), (10000, 10000), (20000, 10000), (30000, 10000), (40000, 4433)]
FILES = {"Ser1": [(2, 0, 1, 2, 3)], "Ser2": [(2, 4, 5, 6)], "Ser3": [(3, 0, 1, 2, 3, 4)]}
NS = "CollatzConjecture.TwoLevelKLambda5"
PRE = "Collatz.Community.Ledger.TwoLevelKLambda5"


def ser_from(b: int, a: int, n: int) -> int:
    return sum(P // ((i + 1) * b ** (i + 1)) for i in range(a, a + n))


def main() -> None:
    vals = {2: [ser_from(2, a, n) for a, n in CH2], 3: [ser_from(3, a, n) for a, n in CH3]}
    A, B = sum(vals[2]), sum(vals[3])
    base = open("base_tpl.lean").read()
    for k, v in {"@@A@@": A, "@@B@@": B, "@@N2P1@@": N2 + 1, "@@N23P2@@": N2 + N3 + 2,
                 "@@N2@@": N2, "@@N3@@": N3}.items():
        base = base.replace(k, str(v))
    open("out/TwoLevelKLambda5Base.lean", "w").write(base)
    lines = []
    for fname, specs in FILES.items():
        for spec in specs:
            b, idx = spec[0], spec[1:]
            ch = CH2 if b == 2 else CH3
            for i in idx:
                a, n = ch[i]
                lines += ["set_option maxRecDepth 100000 in",
                          f"theorem ser{b}_c{i} : serFrom {b} {a} {n} = {vals[b][i]} := by decide +kernel", ""]

    def chain(b: int, k: int) -> str:
        t = f"ser{b}_c0"
        for i in range(1, k):
            t = f"serFrom_split ({t}) ser{b}_c{i}" if i > 1 else f"serFrom_split {t} ser{b}_c{i}"
        return t

    logs = open("logs_tpl.lean").read()
    imports = f"import {PRE}Base"
    for k, v in {"@@IMPORTS@@": imports, "@@CHUNKS@@": "\n".join(lines), "@@CHAIN2@@": chain(2, len(CH2)), "@@CHAIN3@@": chain(3, len(CH3)),
                 "@@N2P1@@": str(N2 + 1), "@@N3P1@@": str(N3 + 1), "@@N2@@": str(N2), "@@N3@@": str(N3)}.items():
        logs = logs.replace(k, v)
    open("out/TwoLevelKLambda5Logs.lean", "w").write(logs)
    print("A digits", len(str(A)), "B digits", len(str(B)))


main()
