"""Verify the six partial walks, all endpoint choices, and the four half walks."""
from check import build, connectivity
from itertools import product
import re

ring = """- A7 A57 A357 C2345678 B345678
B15 B15A6 B1C4567 B6A13478 B468C12 B2468
B125 B5A128 A12458 C23478 B8C234 B348
B123 A1238 C134 A245 C3456 B456
B13 B3A18 C2378 A12467 B27C345 B2457
B1245 B12C345 A1248 C2378 B8C23 B38"""
half = """- C2 A123 B123
B2 C12 A23B1 B13
B3 A23 C12 B12
B23 A123 C2B1 B1"""

def images(s):
    for sign,offset in product([1,-1],range(8)):
        x = {(sign*i+offset)%8 for i in range(8) if s>>i&1}
        for y in (x,set(range(8))-x):
            yield ''.join(str(i+1) for i in sorted(y))

def canonical(s):
    return min(images(s),key=lambda w:(len(w),w))

def verify(cycle):
    names,_,nbr=build(cycle)
    def decode(word):
        return sum(1<<names.index(char.lower()+i)
                   for char,nums in re.findall('([ABC])([0-9]+)',word) for i in nums)
    con=connectivity(nbr)
    def check(w):
        for x in w:
            assert all(not (x>>i&1 and x&b) for i,b in enumerate(nbr))
        assert all(con(x^y) for x,y in zip(w,w[1:]))
    union=set()
    for row in (ring if cycle else half).splitlines():
        w=[decode(z) for z in row.split()]
        check(w)
        if not cycle:
            assert w[0]^w[-1]==7 and any(x&decode('A3') for x in w)
            continue
        holes=255^(w[0]|w[-1])
        assert holes.bit_count()==2 and not w[0]&w[-1]
        reps=set()
        for s in range(256):
            if s&~holes: continue
            walk=w.copy()
            for i in range(8):
                if not (holes>>i)&1: continue
                hit=[j for j,x in enumerate(w) if x&nbr[i]]
                assert hit and not any(x>>i&1 for x in w)
                extra=range(min(hit)) if s>>i&1 else range(max(hit)+1,len(w))
                for j in extra: walk[j]|=1<<i
            check(walk)
            assert walk[0]^walk[-1]==255
            reps.add(canonical(walk[0]))
        print(row,'covers',sorted(reps,key=lambda w:(len(w),w)))
        union.update(reps)
    if cycle:
        assert union=={canonical(s) for s in range(256)}
        print(len(union),'classes')
if __name__=='__main__':
    verify(True)
    verify(False)
    print('All walks passed.')
