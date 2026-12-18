from itertools import combinations as C
E = set(C(range(7), 2))

def connected(S):
    t = {min(S)}
    while True:
        u = t | {v for v in S-t if any(tuple(sorted((v,w))) in G for w in t)}
        if u == t:
            return t == S
        t = u

def four(S):
    return all(connected(set(S)-set(T)) for T in C(S,3))

a = b = 0
for M in C(E,5):
    G = E-set(M)
    if any(four(S) for k in range(5,8) for S in C(range(7),k)):
        continue
    a += 1
    b += any(not G.intersection(C(T,2)) for T in C(range(7),3))
print(a,b)
assert (a,b) == (315,0)
