"""Exact lower-left anchored packing. Python 3, standard library only.

Input to solve: distinct pairs in [0,1]^2 including (0,0), as fractions,
integers, or decimal/fraction strings. Returns rectangles (x,y,X,Y) in
the input order. The command line accepts and emits JSON, using strings
for exact rational outputs. Points given zero area get (x,y,x,y).
"""
from fractions import Fraction as F
import sys
import json
from examples import area, scores, outside, tile, alpha, origin, one, require

target=F('0.41376702')
reserve=F(1,10**9)

def exact(t):
    return F(str(t))

def verify(points,rects):
    """Direct geometric postcondition check. Does not evaluate tower charges."""
    require(len(points)==len(rects))
    for i,(x,y,X,Y) in enumerate(rects):
        require(points[i]==(x,y) and 0<=x<=X<=1 and 0<=y<=Y<=1)
        for u,v in points:
            require(not (x<u<X and y<v<Y))
        if x<X and y<Y:
            for u,v,U,V in rects[:i]:
                if u<U and v<V:require(x>=U or u>=X or y>=V or v>=Y)
    require(area(rects)>=target)
    return area(rects)

def regularize(P):
    """Order-preserving perturbation and a coordinate-wise retraction."""
    n=len(P)
    if all(len({f(p) for p in P})==n for f in [lambda p:p[0],lambda p:p[1],sum]) and all(
            0<x<1 and 0<y<1 for x,y in P if (x,y)!=origin):
        return P,lambda r:r
    d=reserve/(8*n**3)
    for f in [lambda p:p[0],lambda p:p[1],sum]:
        vals=sorted({f(p) for p in P})
        for a,b in zip(vals,vals[1:]):d=min(d,(b-a)/8)
    tx={one:one}
    ty={one:one}
    S=[]
    for i,(x,y) in enumerate(sorted(P)):
        xx=(1-d)*x+d*i/n
        yy=(1-d)*y+d*i/n
        tx[xx],ty[yy]=x,y
        S.append((xx,yy))
    require(len(set(map(sum,S)))==len(tx)-1==len(ty)-1==n)
    def undo(r):
        x,y,X,Y=r
        return tx[x],ty[y],tx[X],ty[Y]
    return S,undo

def switch(P,p,T,A):
    """The constructive alternative of Sections 18 to 20."""
    px,py=p
    w,h=T[-1][0],T[0][1]
    d=F('.05')+20*A
    i=max(j for j,(_,y) in enumerate(T) if y>h-d)
    j=min(j for j,(x,_) in enumerate(T) if x>w-d)
    require(i<j)
    l,r=px+T[i][0],py+T[j][1]
    H,W=py+T[i][1],px+T[j][0]
    strips=max((outside(P,l,r,H,W,m) for m in (False,True)),key=area)
    inner=[(px+T[z][0],py+T[z+1][1]) for z in range(i,j)]
    boxes=[(x,y,X,one) for (x,y),(X,_) in zip(inner,inner[1:]+[(one,None)])]
    return strips,boxes

def recurse(P,stats,exercise=False):
    n=len(P)
    if n==1:return [(F(0),F(0),one,one)]
    S,undo=regularize(P)
    if S is not P:stats['perturbations']+=1
    rows=[]
    first=[]
    for p in S:
        T=tile(S,p)
        x,y=max(T,key=lambda c:c[0]*c[1])
        rows.append((p,T))
        first.append((*p,p[0]+x,p[1]+y))
    goal=target+reserve/(n-1)
    if not exercise and area(first)>=goal:
        rects=first
        stats['ordinary']+=1
    else:
        def score(row):
            p,T=row
            A,B,C,g=scores(p,T)
            return (alpha*B-C-g)/A
        p,T=max(rows,key=score)
        A=max(x*y for x,y in T)
        strips,boxes=switch(S,p,T,A)
        rects=strips[:]
        stats['switches']+=1
        stats['boxes']+=len(boxes)
        for x,y,X,Y in boxes:
            dx,dy=X-x,Y-y
            child=[((u-x)/dx,(v-y)/dy) for u,v in S if x<=u<X and y<=v<Y]
            require(origin in child and len(child)<n)
            for u,v,U,V in recurse(child,stats):
                rects.append((x+dx*u,y+dy*v,x+dx*U,y+dy*V))
    require(area(rects)>=goal)
    recovered=[undo(r) for r in rects]
    require(area(recovered)>=target+reserve/n)
    return recovered

def solve(points,stats=None):
    P=[tuple(map(exact,p)) for p in points]
    if len(set(P))!=len(P) or origin not in P or not all(0<=x<=1 and 0<=y<=1 for x,y in P):
        raise ValueError("Provide distinct points of the unit square including the origin")
    if stats is None:stats={}
    stats.update(ordinary=0,perturbations=0,switches=0,boxes=0)
    used=recurse(P,stats)
    mapping={(x,y):(x,y,X,Y) for x,y,X,Y in used}
    require(len(mapping)==len(used))
    result=[mapping.get(p,(*p,*p)) for p in P]
    verify(P,result)
    return result

if __name__=='__main__':
    stats={}
    rectangles=solve(json.load(sys.stdin,parse_float=F),stats)
    print(json.dumps(dict(area=str(area(rectangles)),rectangles=[[str(v) for v in r] for r in rectangles],stats=stats),indent=2))
