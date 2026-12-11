import pickle,collections
CS=pickle.load(open('cs.pkl','rb'))
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
print(len(CS),sum(map(len,CS)),max(map(len,CS)))
print('v2',sorted(collections.Counter(v(N,2) for c in CS for N,r in c).items()))
print('v3',sorted(collections.Counter(v(N,3) for c in CS for N,r in c).items()))
