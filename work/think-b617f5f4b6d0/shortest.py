"""Shortest word (BFS by length) from class (A0,B0) to target (A1,B1), letters as in descent.py."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import moves
def bfs(A0,B0,A1,B1,G,K,maxlen):
    seen={(A0,B0):None}; fr=[(A0,B0)]; lim=A0<<K
    for d in range(maxlen):
        nf=[]
        for a,b in fr:
            for l,a3,b3 in moves(a,b,G,True):
                if a3>lim or (a3,b3) in seen or a3+b3<2: continue
                seen[(a3,b3)]=(l,a,b)
                if (a3,b3)==(A1,B1):
                    w=[];s=(a3,b3);st=[s]
                    while seen[s]: w.append(seen[s][0]); s=seen[s][1:]; st.append(s)
                    return ''.join(reversed(w)), list(reversed(st))
                nf.append((a3,b3))
        fr=nf
    return None
if __name__=="__main__":
    a=list(map(int,sys.argv[1:]))
    r=bfs(a[0],a[1],a[2],a[3],a[4],a[5],a[6])
    print(r[0] if r else None)
    if r: print(' ~ '.join(f"{A}t{B:+d}" if B else f"{A}t" for A,B in r[1]))
