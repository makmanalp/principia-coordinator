# Larger, independently seeded rerun of the square-root block statistic at j = 2048 and 8192 (world 3x+1).
import sys, importlib.util
spec = importlib.util.spec_from_file_location("e4", sys.argv[1]); e4 = importlib.util.module_from_spec(spec); spec.loader.exec_module(e4)
for j, pairs, seed in ((2048, 100000, 4242), (8192, 30000, 9191)):
    k = j//2; cnt = e4.run(1, j, k, pairs, seed); out = []
    for idx in (0, 1):
        ones = sum(v*(la[idx] + lb[idx]) for (la, lb), v in cnt.items())
        dis = sum(v for (la, lb), v in cnt.items() if la[idx] != lb[idx])
        rho, r, se = e4.ratio(ones, dis, pairs); out.append("rho=%.4f ratio=%.4f+-%.4f" % (rho, r, se))
    print("j=%5d k=%5d pairs=%6d seed=%d  visits5: %s | upper: %s" % (j, k, pairs, seed, out[0], out[1]), flush=True)
