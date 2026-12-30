"""Fugue: prior-art sweep, rows 105-207 of the 29/30 Dec corpus rows: note search per paper (own code)."""
import subprocess, sys, time
Q = {
 105: ["ordered parity tree coefficient below one", "Winkler parity tree"],
 110: ["interruption content one mountain", "Cerdá Bennassar"], 113: ["interruption duration logarithm of content"],
 118: ["descent lengths determine peak", "itinerary between peaks"],
 115: ["first-meeting witness", "uniform logarithmic first-exit bound"],
 116: ["mechanical Collatz series", "continued fraction mismatch parity"],
 127: ["discrepancy span positive cycle", "adjacent Collatz orbits"],
 133: ["error spectrum positive cycles", "Collatz error spectrum dichotomy"],
 138: ["first entry into [1,B] logarithmic steps", "explicit predecessor bounds inverse paths"],
 144: ["signed sums S-units trajectory", "sum of two signed 2^a 3^b terms"],
 147: ["overlapping 111 low bits excursion"], 153: ["111 in low bits minimum odd inputs"],
 149: ["adjacent interchange first contact", "swap two parities first meeting"],
 152: ["barrier survey seven walls", "model barrier non-existence barrier"],
 154: ["Lyapunov function binary factor counts", "k-abelian equivalence quotient cycle"],
 158: ["runs of equal halving counts cycle", "Levchenko runs"],
 160: ["Furstenberg slicing 2-adic Collatz", "times 2 times 3 invariant closed set dimension"],
 165: ["digit sums base 2 and base q cycles", "Stewart digit sum finitely many cycles"],
 166: ["polynomial Collatz map finite field", "Behajaina Paran"],
 175: ["single-shell plunge injection", "ballot closure sub-entropic"],
 187: ["normal parity record sparse editing", "arbitrary binary sequence parity stream"],
 190: ["seven certificates least counterexample same integer", "Said Duran certificates"],
 191: ["Applegate Lagarias Conjecture C", "pruned tree uniform growth 4/3"],
 200: ["Extremal Limit Conjecture Applegate Lagarias", "pruned level size profile 3-adic units"],
 197: ["weighted pruned tree parity frequencies"], 199: ["pruned tree odd count Bin(k,1/4)", "Garcia-Labiad individual-depth limit"],
 161: ["giant cycles generalized Collatz maps", "Matthews Watts multiplier cycles resonance"],
 168: ["Mahler series base 3/2", "Nishioka Mahler"],
 202: ["automaton cycles lifting Diophantine", "weighted quotient automata"],
 207: ["height polynomial rational cycle denominator", "denominator recovery rational cycle"],
 132: ["27-class residue lane drift", "record drift obstruction"],
 134: ["dyadic first crossing drift ceiling", "excursion cylinders maximal inequality"],
 139: ["suffix minima dyadic shells census"],
 186: ["run excursion compatibility record gap"],
 173: ["Collatz number field S-integers density one", "Matthews Hasse maps"],
 194: ["qx+d cycles conditional abc explicit", "generalized qx+d cycle bound"],
 189: ["proof mining metastability Collatz"],
}
out = open(sys.argv[1], "w")
for i in sorted(Q):
    for q in Q[i]:
        try:
            r = subprocess.run(["./p", "notes", "search", q, "--limit", "4"], capture_output=True, text=True, timeout=90).stdout
        except Exception as e:
            r = ""
        hits = [l for l in r.splitlines() if l.startswith("n-")]
        out.write("## %d | %s\n" % (i, q))
        for h in hits:
            f = h.split("\t"); out.write("   %s %s %s %s\n" % (f[0], f[1][:10], f[2], f[4][:120] if len(f) > 4 else ""))
        out.flush(); time.sleep(0.4)
