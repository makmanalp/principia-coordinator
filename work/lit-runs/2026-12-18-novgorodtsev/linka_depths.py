from linka_counts import Tk
# note's lower contact at clocks (21+k, 22+k), j mod 2^k, compare with paper C_k (1,24,300,6487,124930)
for k in (6,9,12,16,20):
    n=0
    for j in range(2**k):
        C=248306482+169869312*j; A=165537586+113246208*j
        n+= Tk(C,21+k)[0]==Tk(A,22+k)[0]
    print(k,n,flush=True)
