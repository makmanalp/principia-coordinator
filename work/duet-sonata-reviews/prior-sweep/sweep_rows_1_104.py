import subprocess, sys, time
Q = {
 6: ["Odlyzko Wilf", "ceil(3x/2) Josephus"], 2: ["Dubickas powers rational modulo 1"], 13: ["Flatto Lagarias Pollington"], 7: ["rational base number system", "Akiyama Frougny Sakarovitch"],
 16: ["m-cycles Simons de Weger", "no m-cycles m ≤"], 21: ["irrationality measure log2 3", "Rhin log 3 measure"], 23: ["Syracuse law lower bound residue", "uniform lower bound Syracuse 3^-n"],
 24: ["Syracuse residue law fixed total"], 26: ["ones-ratio moderate deviations"], 40: ["cycle length lower bound odd terms", "rotating cut"], 55: ["rotation mismatches cycle", "rotation distance cycles"],
 45: ["step counts equidistributed modulo q"], 49: ["inverse paths count 3-adic root"], 56: ["preimages prescribed odd count"], 58: ["consecutive integers common endpoint same odd count"],
 63: ["first meeting smaller orbit", "first time orbit visits smaller start"], 64: ["maximum inverse gain tail", "Haar inverse gain P^-2"], 65: ["inverse paths common length exponent sum"],
 66: ["factor complexity itinerary", "algebraic 2-adic parity word"], 76: ["gcd 2^A - 3^N", "rational cycles gcd"], 84: ["Fourier uniformity invariant set", "coalescence affine rows"],
 94: ["coalescence multiplier three", "generalised maps coalescence budget"], 96: ["anchor ternary gap"], 97: ["Fourier energy Syracuse law", "Tao characteristic function decay"],
 104: ["coefficient stopping time Terras", "first coefficient crossing"], 90: ["paradoxical sequences", "coefficient below one endpoint not smaller"], 78: ["modular Collatz graph spectrum", "Jordan form adjacency 3^a"],
 81: ["image of dyadic interval"], 36: ["automatic relations termination", "disjunctively well-founded"], 74: ["3^B divides x+1 first return"], 69: ["five walls", "where routes die"], 18: ["valuation cylinders compression"],
 67: ["algebraic degree parity coordinates"], 19: ["Sturmian seeds"], 79: ["predecessor density bound Krasikov Lagarias"], 31: ["square classes differences"], 50: ["meeting classes clock residues", "meeting time parity"], 54: ["meeting times modulo"],
}
out = open(sys.argv[1], "w")
for i in sorted(Q):
    for q in Q[i]:
        r = subprocess.run(["./p", "notes", "search", q, "--limit", "4"], capture_output=True, text=True, timeout=90).stdout
        hits = [l for l in r.splitlines() if l.startswith("n-")]
        out.write("## %d | %s\n" % (i, q))
        for h in hits:
            f = h.split("\t"); out.write("   %s %s %s %s\n" % (f[0], f[1][:10], f[2], f[4][:110]))
        out.flush(); time.sleep(0.3)
