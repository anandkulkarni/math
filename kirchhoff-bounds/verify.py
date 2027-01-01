"""Enumerate labelled graphs without isolated vertices. Compare original formulas
using exact arithmetic in Q[s]/(s²-x²), including rational x."""
from fractions import Fraction as F
from itertools import combinations
for n in range(3,7):
    r=n-1
    edges=list(combinations(range(n),2))
    count=0
    for mask in range(1<<len(edges)):
        E=[e for i,e in enumerate(edges) if mask>>i&1]
        d=[sum(i in e for e in E) for i in range(n)]
        if not min(d):continue
        m=len(E)
        z=2*sum(F(1,d[i]*d[j]) for i,j in E)/(n*r)
        # (B6-B3)(1+x)(r-x)=a+b*x
        B6=r+2*m*(n-2)
        a=B6*(r-z)-2*m*(r+(n-2)**2)
        b=B6*(r-1)-2*m*((n-2)**2-1)
        assert a>0 and b>=0 or (b<0 and a>0 and a*a>b*b*z) or (b>0 and a<=0 and b*b*z>a*a) or (2*m==n*r and a*a==b*b*z and a*b<=0)
        if 2*m==n*r:assert a+b*F(1,r)==0
        count+=1
    print(n,count)
