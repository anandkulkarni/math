"""Exact integer sampler for van der Hoek A.7. Python 3.9+, no dependencies.
Run python3 tree_sampler.py for tests. Input w[k] = exp(beta*mu[k+1])/k!
up to a common scale; use integers or fractions.Fraction. Forbidden = 0.
"""
from fractions import Fraction
from math import lcm, factorial
from random import Random

def multiply(a,b):
    """Karatsuba product, equal lengths, zero padding implicit."""
    n=len(a)
    c=[0]*(2*n-1)
    if n<=32:
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]+=x*y
        return c
    h=(n+1)//2
    def parts(p):
        lo,hi=p[:h],p[h:]+[0]*(2*h-n)
        return lo,hi,[x+y for x,y in zip(lo,hi)]
    u,v,w=map(multiply,parts(a),parts(b))
    c.extend([0]*(4*h-1-len(c)))
    for i,(x,y,z) in enumerate(zip(u,v,w)):
        c[i]+=x
        c[i+h]+=z-x-y
        c[i+2*h]+=y
    return c[:2*n-1]

class Sampler:
    def __init__(self,n,weights):
        if n<2: raise ValueError('need at least two vertices')
        self.n=n
        m=n-2
        w=list(map(Fraction,weights[:m+1]))
        if not w or min(w)<0 or not w[0]: raise ValueError('invalid or missing leaf weight')
        scale=lcm(*(x.denominator for x in w))
        p=[int(x*scale) for x in w]
        while not p[-1]: p.pop()
        self.rows={1:p}
        def row(r):
            if r not in self.rows:
                a,b=row(r//2),row(r-r//2)
                d=max(len(a),len(b))
                self.rows[r]=multiply(a+[0]*(d-len(a)),b+[0]*(d-len(b)))[:min(m+1,len(a)+len(b)-1)]
            return self.rows[r]
        root=row(n)
        if len(root)<=m or not root[m]: raise ValueError('infeasible degree support')

    def splits(self,r,s):
        a,b=self.rows[r//2],self.rows[r-r//2]
        for j in range(max(0,s-len(b)+1),min(s+1,len(a))):
            yield j,a[j]*b[s-j]

    def sample(self,rng=None):
        """Return labelled degrees in vertex order. Pass a Random instance for reproducibility."""
        rng=Random() if rng is None else rng
        out=[]
        def visit(r,s):
            if not s:
                out.extend([1]*r)
                return
            if r==1:
                out.append(s+1)
                return
            ticket=rng.randrange(self.rows[r][s])
            for j,mass in self.splits(r,s):
                ticket-=mass
                if ticket<0:
                    visit(r//2,j)
                    visit(r-r//2,s-j)
                    return
            raise ArithmeticError
        visit(self.n,self.n-2)
        return out

if __name__=='__main__':
    from itertools import product
    from math import prod
    rng=Random(42)
    for d in [33,34,65,101,256]:
        a,b=([rng.randrange(100) for _ in range(d)] for _ in range(2))
        assert multiply(a,b)==[sum(a[i]*b[k-i] for i in range(max(0,k-d+1),min(k+1,d))) for k in range(2*d-1)]
    checked=0
    for n in range(2,9):
        for w in ([1,2,3,4],[3,0,2,1],[1,0,1,0],[2,3,0,0]):
            expected={x:prod(w[i] for i in x) for x in product(range(4),repeat=n) if sum(x)==n-2 and all(w[i] for i in x)}
            try: model=Sampler(n,w)
            except ValueError:
                assert not expected
                continue
            def law(r,s):
                if r==1: return {(s,):Fraction(1)}
                result={}
                for j,mass in model.splits(r,s):
                    if not mass: continue
                    for a,p in law(r//2,j).items():
                        for b,q in law(r-r//2,s-j).items():
                            result[a+b]=Fraction(mass,model.rows[r][s])*p*q
                return result
            z=sum(expected.values())
            assert law(n,n-2)=={x:Fraction(v,z) for x,v in expected.items()}
            checked+=len(expected)
            for _ in range(20): assert tuple(k-1 for k in model.sample(rng)) in expected
    print('Exact labelled probabilities verified:',checked)
    for n in (35,64,101):
        model=Sampler(n,[Fraction(1,factorial(i)) for i in range(n-1)])
        assert model.rows[n][n-2]==factorial(n-2)**(n-1)*n**(n-2)
        assert sum(model.sample(rng))==2*n-2
    print('Cayley normalization and Karatsuba checks passed')
