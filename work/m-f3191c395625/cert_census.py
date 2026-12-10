# Census of the one-family certificate (descent.tsv: r h word; row covers k = r+h*j, n = 4k+3).
# Counts rows with comparison letters (G/R), the largest number of comparisons in one row,
# and the density (among all positive integers) of the integers n whose row uses a comparison.
import sys
from fractions import Fraction
rows=0; gated=0; mx=0; tot=0; dens=Fraction(0); alld=Fraction(0)
for line in open(sys.argv[1]):
    p=line.split()
    if len(p)<3: continue
    r,h,w=int(p[0]),int(p[1]),p[2]
    g=w.count('G')+w.count('R')
    rows+=1; tot+=g; alld+=Fraction(1,h)
    if g: gated+=1; dens+=Fraction(1,h); mx=max(mx,g)
print("rows",rows,"rows with comparisons",gated,"comparison uses",tot,"max per row",mx)
print("coverage of k (should be 1):",float(alld))
print("density of k with a comparison row: %.6f ; of n=4k+3 among integers: %.6f"%(float(dens),float(dens/4)))
