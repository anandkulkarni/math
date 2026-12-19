"""Numerical stress test of (2). Float diagnostics, separate from armscheck.py."""
from math import log,exp,sqrt,fsum
from random import Random
from sys import argv

R=4.8
k=.33
beta=.266
nu=1+k+beta
b=(R+1/R)/2
d=.532
tau=1+k+d/2
alpha=1+b
delta=b*log(R)-(R-1/R)/2
rng=Random(873983)
U=rng.random

def area(l,r,t0,t1,height):
    # Integrate the overlap with a half-plane by splitting at the two
    # threshold crossings. Parameter runs from 0 to 1.
    if min(t0,t1)>=r:return 0.
    if max(t0,t1)<=l:return height*(r-l)/2
    u,v=sorted((t0,t1))
    if u==v:return height*(r-max(u,l))/2
    a=max(0,min(v,l)-u)
    e=max(l,u);f=min(r,v)
    return height*(a*(r-l)+max(0,f-e)*((r-e)+(r-f))/2)/(2*(v-u))

def objective(X,Y,px,py,sigma):
    p=px+py
    t=max(0,(d/tau-p)/sigma)
    terms=[alpha*X[0]*Y[0]]
    for i in range(1,len(X)):
        x,y=X[i-1],Y[i-1]
        xx,yy=X[i],Y[i]
        l=x-y;r=xx-yy;H=x+yy
        terms.append(alpha*(xx-x)*yy)
        total=(r-l)*H/2
        for a,c,z in ((l,r,px-py),(-r,-l,py-px)):
            base=(1-k+k*p-z)/sigma
            knots=[0,min(max(0,(2*beta/nu-p)/sigma),H),min(t,H),H]
            def cutoff(h):
                s=p+sigma*h
                return base+k*h+(max(0,d-tau*s)-max(0,2*beta-nu*s))/(2*sigma)
            for g,h in zip(knots,knots[1:]):
                if h>g:total-=area(a,c,cutoff(g),cutoff(h),h-g)
        terms.append(-total)
    q=1+k
    start=0
    for end,height in zip(X,Y):
        # Apply each triangle weight by integrating its vertical cross-sections.
        for u,v in [(beta,q),(q,beta)]:
            def level(x):return ((beta-u*px-v*py)/sigma-u*x)/v
            terms.append(-2*beta*q/nu*area(-height,0,-level(start),-level(end),end-start))
        start=end
    return fsum(terms)-alpha-delta

def trial(mode):
    if mode==0:
        z=exp(1.7+U()*19);w=exp((U()-.5)*.55)
        X=[sqrt(w/z),sqrt(w*z)]
    elif mode==1:
        X=sorted(exp(6*U()-3) for _ in range(rng.randrange(2,18)))
    elif mode==2:
        a=sqrt(R)
        X=[1/a,a]
        for j in range(rng.randrange(1,10)):
            X.append(X[-1]*(1+.3*U()**4))
    elif mode==3:
        X=sorted(exp(2*U()-1) for _ in range(3))
        X=[X[0],X[2]]
    elif mode==4:
        z=exp(U()*18+1.7)
        w=1/sqrt(1-k)
        X=[sqrt(w/z),sqrt(w*z)]
    elif mode==5:
        X=sorted(exp(3*U()-1.5) for _ in range(16))
        Y=[1/x for x in X]
        for i in range(len(X)):
            if U()<.45:X[i]=X[i]*U()
            else:Y[i]=Y[i]*U()
        X.sort();Y.sort(reverse=True)
        norm=max(x*y for x,y in zip(X,Y))
        Y=[y/norm for y in Y]
    else:
        X=sorted(exp(3*U()-1) for _ in range(12))
        Y=[1/x for x in X]
        Y[-1]*=U()
        X[0]*=U()
    if mode<5:Y=[1/x for x in X]
    sigma=min(1/X[-1],1/Y[0])
    if mode!=0 and U()<.45:sigma*=U()
    px=(1-X[-1]*sigma)*(1 if U()<.5 else U())
    py=(1-Y[0]*sigma)*(0 if U()<.5 else U())
    if mode==4:px,py=1-X[-1]*sigma,0.
    return objective(X,Y,px,py,sigma)

for i in range(7):
    count=int(argv[1]) if len(argv)>1 else 10000
    result=max(trial(i) for _ in range(count))
    print("family",i,"cases",count,"max signed excess",result,flush=True)
    if result>1e-7:raise ArithmeticError("Positive excess")
