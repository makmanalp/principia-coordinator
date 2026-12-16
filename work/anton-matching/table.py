#!/usr/bin/env python3
# runs ./fast greedy-exact families over lg values and prints deficit/X tables (stdlib)
import subprocess,sys,re
q=sys.argv[1]; lgs=[int(x) for x in sys.argv[2].split(',')]
fams=[("plain",["plain"]),
 ("drop K=1 (cd=ab)",["drop","1","1"]),("drop K=101/100",["drop","100","101"]),("drop K=21/20",["drop","20","21"]),("drop K=5/4",["drop","4","5"]),("drop K=4/3",["drop","3","4"]),("drop K=3/2",["drop","2","3"]),("drop K=2",["drop","1","2"]),("drop K=4",["drop","1","4"]),
 ("out comparable rho=4/3",["filt","4","3"]),("out ratio<=2",["filt","2","1"]),("out ratio<=4",["filt","4","1"]),("out ratio<=16",["filt","16","1"]),("out ratio<=64",["filt","64","1"]),("out ratio<=1024",["filt","1024","1"]),
 ("out both<=600",["cap","600"]),("out both<=2^12",["cap","4096"]),("out both<=2^14",["cap","16384"]),
 ("res (a,b) mod 3",["res","0","3"]),("res (a,b) mod 9",["res","0","9"]),("res (a,b) mod 27",["res","0","27"]),("res (a,b) mod 5",["res","0","5"]),("res (a,b) mod 7",["res","0","7"]),("res (a,b) mod 4",["res","0","4"]),
 ("res a mod 3",["res","1","3"]),("res a mod 9",["res","1","9"]),("res a mod 27",["res","1","27"]),("res {a,b} mod 3",["res","3","3"]),("res {a,b} mod 9",["res","3","9"]),("res ab mod 3",["res","4","3"]),("res ab mod 9",["res","4","9"]),
 ("res (a,b) mod 3 + drop 2",["res","0","3","1","2"]),
]
print(f"q={q}: deficit/X (matching size = B - deficit) at lg X =",lgs)
for name,a in fams:
    row=[]
    for lg in lgs:
        o=subprocess.run(["./fast",q,str(lg)]+a,capture_output=True,text=True).stdout
        if a[0]=="plain":
            m=re.search(r"D-B=(-?\d+)",o); row.append("D-B=%s"%m.group(1))
        else:
            m=re.search(r"deficit=(\d+) def/X=([\d.]+)",o); row.append("%s (%s)"%(m.group(2),m.group(1)))
    print(f"| {name} | "+" | ".join(row)+" |")
