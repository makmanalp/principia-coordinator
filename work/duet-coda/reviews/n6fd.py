exec(open('af6.py').read().split('print(f"L =')[0])
c = D("0.99998") * ln3 / (D("2.54") * D("1.000001"))
print(f"c_* = {float(c):.8f} (>= .4325154)")
cb = D("0.4325154"); Rb = D("0.4384457")
rows = [(640, 660, "0.301"), (660, 680, "0.281"), (680, 700, "0.264"), (700, 720, "0.251"), (720, 740, "0.241"), (740, 760, "0.236"), (760, 773, "0.236")]
claimed = [".3785238817", ".3893571637", ".3996642295", ".4094167517", ".4185975435", ".4272028230", ".4324903446"]
F = D("0.640") * L
for (lo, hi, vs), cl in zip(rows, claimed):
    v = D(vs)
    for i in range(lo, hi): F = F + (F + R - 2 * cb + T(i, v, D(1))) / (h * v)
    print(f"F_{hi} = {float(F):.10f} (claimed upper {cl}): {F <= D(cl)}")
print(f"1e7*T_773(.236,1) = {float(T(773, D('0.236'), D(1))*10**7):.1f} (<= 877689)")
t = D("0.585"); T0 = T(773, D(0), t); print(f"T_773(0,.585) = {float(T0):.7f} (<= .0654852)")
br = t * Rb + D("0.0654852") - (1 - D("0.415") * D("0.615")) * cb; print(f"bracket with stated bounds = {float(br):.12f} (claimed -.000150722535)")
print(f"c - F_773 = {float(cb - F):.10f} (claimed margin with his F: {float(cb - D('.4324903446')):.10f})")
import math
print("exponent checks: .614/.99998 =", .614/.99998, "; one type: .99999+1.228-2 =", .99999+1.228-2, "; 2.54*.227 =", 2.54*.227, "; 3*.227-.577 =", 3*.227-.577)
