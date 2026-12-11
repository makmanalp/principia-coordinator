D303=596135824484527865051498132901
D314=198711941494842621683832655278
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def run(j,x):
    s=1
    for _ in range(j):
        if x%2: s*=3
        x=T(x)
    return x,s
def head(j,c,p,m):
    x,s=run(j,2**j-c); return x==p-m and s==p and c<=2**j and m<=p
print("lo303 347",head(347,D303,3**160,44))
print("hi303 461",head(461,9*D303+1,3**233,1330))
print("lo314 461",head(461,D314,3**236,1330))
print("hi314 347",head(347,9*D314+1,3**159,44))
print("n9",head(9,197,81,31))
print("res",(2**468-D303)%1152,(2**468-D314)%1152, 2**468*9%1152)
# W from ExactGateLowCylinders price: need multiplier; compute in Lean by decide. fee unknown here
