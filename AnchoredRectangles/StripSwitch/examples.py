"""Exact diagnostics for the switch using concrete generic point sets.

No symbolic libraries needed. All lengths are rational. Tower charges and
triangle charges use polygon clipping, independent of the analytic estimates.
To test the recursive interface, check its domains and the area guaranteed
if each subproblem attains the inductive target. This does not prove induction.
"""
from fractions import Fraction as F
from random import Random
from itertools import combinations
import sys
K=F(33,100)
q=1+K
beta=q/5
lam=F(33,40)
R=F(24,5)
b=(R+1/R)/2
alpha=1+b
v=(R-1)/(R+1)
lo=2*sum(v**j/j for j in range(1,82,2))
hi=lo+2*v**83/(83*(1-v*v))
M=1+1/R+b*hi
origin=(F(0),F(0))
one=F(1)
def require(ok):
    if not ok:raise ArithmeticError("example check failed")
def clip_area(l,r,B,T,f):
    poly=[(l,B),(r,B),(r,T),(l,T)]
    out=[]
    for i,p in enumerate(poly):
        a=poly[i-1]
        v,w=f(*a),f(*p)
        if (v<0)!=(w<0):
            t=v/(v-w)
            out.append(tuple(x+t*(y-x) for x,y in zip(a,p)))
        if w>=0:out.append(p)
    return sum((out[i-1][0]*y-out[i-1][1]*x for i,(x,y) in enumerate(out)),F(0))/2
def tile(P,p):
    x,y=p
    prev=[(max(F(0),u-x),max(F(0),v-y)) for u,v in P if u+v>x+y]
    C=[]
    h=one-y
    for d,t in sorted(prev):
        if t<h:
            if d>0:C.append((d,h))
            h=t
    if h>0:C.append((one-x,h))
    return C
def scores(p,corners):
    px,py=p
    B=C=P=A=F(0)
    x=F(0)
    for X,Y in corners:
        A=max(A,X*Y)
        B+=(X-x)*Y
        for a,d in [(1,5),(5,1)]:
            P+=lam*beta*clip_area(x+px,X+px,py,Y+py,lambda u,v:1-a*u-d*v)
        if x:
            l=px-py+x-y
            r=px-py+X-Y
            bot=px+py
            top=bot+x+Y
            # integrate in (D,s), including the Jacobian
            C+=(r-l)*(top-bot)/2
            for sign in (-1,1):
                C-=clip_area(l,r,bot,top,lambda d,s:sign*d-(1-K+K*s))/2
        x,y=X,Y
    return A,B,C,P
def outside(P,l,r,H,W,mirror=False):
    if mirror:
        return [(y,x,Y,X) for x,y,X,Y in outside([(y,x) for x,y in P],r,l,W,H)]
    vert=sorted((x,y) for x,y in P if x<l and y<H)
    hori=sorted((y,x) for x,y in P if y<r and l<=x<W)
    return [
        (x,y,X,H) for (x,y),(X,_) in zip(vert,vert[1:]+[(l,None)])]+[
        (x,y,W,Y) for (y,x),(Y,_) in zip(hori,hori[1:]+[(r,None)])]
def area(rects):
    return sum((X-x)*(Y-y) for x,y,X,Y in rects)
def test(P,p,required=False):
    for key in [lambda a:a[0],lambda a:a[1],sum]:
        require(len(set(map(key,P)))==len(P))
    T=tile(P,p)
    A,B,C,g=scores(p,T)
    gap=(alpha*B-C-g-M*A)/A
    if required:require(gap>0)
    if gap<=0:return None
    px,py=p
    s=px+py
    w,h=T[-1][0],T[0][1]
    require(s<F(1,3) and gap<F('.006'))
    require(2-s-w-h+20*A<F('.1064')*(1-3*s))
    d=F('.05')+20*A
    require(all((y<F('.27') or y>h-d) and (x<F('.27') or x>w-d) for x,y in T))
    i=max(j for j,(_,y) in enumerate(T) if y>h-d)
    j=min(j for j,(x,_) in enumerate(T) if x>w-d)
    require(i<j)
    l,r=px+T[i][0],py+T[j][1]
    H,W=py+T[i][1],px+T[j][0]
    strips=max((outside(P,l,r,H,W,m) for m in (False,True)),key=area)
    inner=[(px+T[z][0],py+T[z+1][1]) for z in range(i,j)]
    boxes=[(x,y,X,one) for (x,y),(X,_) in zip(inner,inner[1:]+[(one,None)])]
    for x,y,X,Y in strips+boxes:
        require((x,y) in P and 0<=x<X<=1 and 0<=y<Y<=1)
    for x,y,X,Y in strips:
        require(not any(x<u<X and y<v<Y for u,v in P))
    for x,y,X,Y in boxes:
        require(x>0 and y>0 and sum(x<=u<=X and y<=v<=Y for u,v in P)<len(P))
    for (x,y,X,Y),(u,v,U,V) in combinations(strips+boxes,2):
        require(X<=u or U<=x or Y<=v or V<=y)
    require(len(set((x,y) for x,y,_,_ in strips+boxes))==len(strips+boxes))
    require(area(strips)+F('.414')*area(boxes)>F('.414'))
    return gap,len(inner),area(strips),area(boxes)
def case(t,e,extra):
    p=(t,t)
    P={origin,p}
    if extra:
        P.update([(t+e,t+e+3*e*e),(t+e+2*e*e,t+e)])
    else:P.add((t+e,t+e))
    return P,p
if __name__=='__main__':
    for t in [F(0),F('.1')]:
        for extra in [False,True]:
            P,p=case(t,F(1,100000),extra)
            print("witness",t,"extra",extra,*(float(x) for x in test(P,p,True)))
    trials=int(sys.argv[1]) if len(sys.argv)>1 else 5000
    rng=Random(518605)
    hits=multi=0
    for _ in range(trials):
        t=F(rng.randrange(0,1700),10000)
        e=F(1,10**rng.randrange(2,9))
        P,p=case(t,e,rng.randrange(2))
        for j in range(rng.randrange(1,10)):
            while True:
                x,y=(F(rng.randrange(1,10**8),10**8) for a in range(2))
                if t and rng.randrange(2):
                    x,y=t*x,t*y
                else:
                    x,y=F(1,4)+3*x/4,F(1,4)+3*y/4
                if all(x!=u and y!=v and x+y!=u+v for u,v in P):break
            P.add((x,y))
        result=test(P,p)
        if result:
            hits+=1
            multi+=result[1]>1
    print('Trials',trials,'triggered',hits,'multiple boxes',multi)
