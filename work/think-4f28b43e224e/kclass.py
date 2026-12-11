# for each admissible class c (c = 2 mod 3, mod 729): smallest representative k=c+729j with -(3^(k-1)-2) in the basin of -1
import json
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def flow(x):
    n=e=0
    while x not in (-1,-5,-17):
        if x%2: e+=1
        x=T(x); n+=1
    return x,n,e
out={}; cyc={-1:0,-5:0,-17:0}; tried=0
for c in range(2,729,3):
    j=0
    while True:
        k=c+729*j
        cy,n,e=flow(-(3**(k-1)-2)); tried+=1; cyc[cy]+=1
        if cy==-1:
            # needs d+3>=n ; grade g = d + k+2-(n-e) >=30
            out[c]=(k,n,e, max(n-3, 28+(n-e)-k, 28))
            break
        j+=1
print("classes",len(out),"tried",tried,cyc)
D=max(v[3] for v in out.values())
print("max threshold D =",D,"at",[ (c,v) for c,v in out.items() if v[3]==D])
print("j>0 classes:",sum(1 for c,v in out.items() if v[0]>=729), "max k",max(v[0] for v in out.values()))
print("c=2:",out[2], "c=5:",out[5])
json.dump(out,open("kclass.json","w"))
