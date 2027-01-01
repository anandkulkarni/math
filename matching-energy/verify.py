"""Exact independent reproduction of the interval sums and polynomial bases."""
from fractions import Fraction as Q
from math import comb
from itertools import product
def P(j):return [comb(j-k,k) for k in range(j//2+1)]
def mul(*ps):
    r=[1]
    for p in ps:
        t=[0]*(len(r)+len(p)-1)
        for i,a in enumerate(r):
            for j,b in enumerate(p):t[i+j]+=a*b
        r=t
    return r
def plus(*ps):return [sum(p[i] for p in ps if i<len(p)) for i in range(max(map(len,ps)))]
for h,b,c,d in product((3,5,6),(1,2),(1,2),(1,2)):
    p=b+c+d
    diff=plus(mul(P(2),P(2),P(p+h-6)),mul([-1],P(p),P(h-2)),
        mul([0,1],P(b-1),P(c-1),plus(P(h+d-2),mul([0,1],P(h-2),P(d-2)))))
    assert min(diff)>=0,(h,b,c,d,diff)
print('24 coefficient bases passed')
def S(z,k):return k if z==1 else (1-z**k)/(1-z)
def f(z):return (1-z+z*z)**2
def B(z):return (1+z**(n-h+1))*S(z,h-1)
def denom(z):return (1+z)*S(z,n+1)+z*B(z)
for n in range(7,24,2):
    h=(n//4)*2+1
    j=n+1 if n==23 else n-5
    total=0
    for i in range(1024):
        a,b=(Q(k,1024)**2 for k in (i,i+1))
        v=B(a)-max(f(a),f(b))*(1+b)*S(b,j)
        t=v*(1+a)/denom(b) if v>=0 else v*(1+b)/denom(a)
        total+=int((10**6*t)//1)
    print(n,h,total)
    assert total>0
