# Python mirror of the Lean engine (positive forms, siteK) for the row-314 depth-55 word
import sys
D314=198711941494842621683832655278
r0=124906673013060178
def siteK(i,c,e):
    if not (7<=i and 3<=c): return 0
    r=e%3456
    if r%144==91 and (3*e-1)%2**min(i,23)!=0: return 122000 if (r//144)%8==5 else 81000
    if r%288==244 and (e-20)%2**min(i,21)!=0: return 128000 if (r//288)%12==9 else 81000
    if r%288==82 and (r//288)%2==0: return 243000
    return 0
capA=243000*2**55*9; capE=243000*r0
def ok(f):
    i,c,e=f; K=siteK(*f)
    return K>0 and K*2**i*3**c<=capA and K*e<capE
def run(word,f):
    sites=[]
    for t in word.split():
        m,k=t[0],int(t[1:])
        for _ in range(1 if m=='F' else k):
            i,c,e=f
            if m=='F':
                for _ in range(k):
                    i,c,e=f; assert i>=1
                    f=(i-1,c,e//2) if e%2==0 else (i-1,c+1,(3*e+1)//2)
            elif m=='E': f=(i+1,c,2*e)
            elif m=='O': assert c>=1 and e%3==2; f=(i+1,c-1,(2*e-1)//3)
            elif m=='N':
                s=(i,c-2,(e+1)//9); assert c>=2 and e%81==8 and ok(s),s; sites.append((s,siteK(*s))); f=s
            elif m=='U':
                assert c>=2 and e%9==1 and ok(f),f; sites.append((f,siteK(*f))); f=(i,c+2,9*e-1)
    return f,sites
wB=open(sys.argv[1]).read().split('\n')
