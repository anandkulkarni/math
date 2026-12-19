"""Check the 49-point construction without forming its entire graph.
For the order upper bound, retain just the targets, available upper neighbors,
and targets whose complete lower neighborhoods occur in each ideal. Directly
check the mixed-pair choices in Proposition 3. For chain distance check closed
neighborhoods at both ends and exhibit a four-step walk.
"""
from itertools import combinations
from collections import Counter

def bit(i): return 1 << i
def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x-=b

def make():
    # Targets 0..7, then h=8. The two sides have indices 0..3 and 4..7.
    lower=[0]*9
    mins=[]
    for j in (0,4):
        ms=0
        for a,b in combinations(range(j,j+4),2):
            z=bit(len(lower))
            lower.append(0)
            ms |= z
            for i in (a,b,8): lower[i] |= z
        mins.append(ms)
        for a in (j+2,j+3):
            z=bit(len(lower))
            lower.append(lower[a])
            lower[a] |= z
            lower[8] |= z
    pivot=len(lower)
    for i in range(8):
        lower.append(bit(i)|bit(8))
    for a in range(4):
        for b in range(4,8): lower.append(bit(a+pivot)|bit(b+pivot))
    for i,v in enumerate(lower):
        for j in bits(v): lower[i]|=lower[j]
    for k in range(len(lower)):
        for i,v in enumerate(lower):
            if v & bit(k): lower[i]|=lower[k]
    assert len(lower)==49 and all(not (bit(i)&v) for i,v in enumerate(lower))
    nbr=[v|sum(bit(j) for j,u in enumerate(lower) if u&bit(i)) for i,v in enumerate(lower)]
    return lower,nbr,pivot,mins

lower,nbr,pivot,mins=make()
ALL=bit(len(nbr))-1
A,B,H,U=15,240,256,255

def component(mask,seed):
    seen=front=seed
    while front:
        reach=0
        for i in bits(front): reach|=nbr[i]
        front=reach&mask&~seen
        seen|=front
    return seen

def connected(mask): return mask!=0 and component(mask,mask&-mask)==mask

def antichains(left=ALL,chosen=0,ideal=0):
    if not left:
        yield chosen,ideal
        return
    j=left.bit_length()-1
    v=bit(j)
    yield from antichains(left^v,chosen,ideal)
    yield from antichains(left&~(v|nbr[j]),chosen|v,ideal|v|lower[j])

def check():
    assert connected(ALL)
    ns,nt=[],[]
    highs=Counter()
    lows=Counter()
    count=0
    for x,I in antichains():
        count+=1
        if x==A or connected(A^x): ns.append(x)
        if x==B or connected(B^x): nt.append(x)
        if I&H:
            assert connected(I)
            highs[I&U,(I>>pivot)&U]+=1
        else:
            assert connected(ALL^I)
            touch=sum(bit(j) for j in range(8) if I&lower[j]==lower[j])
            good=0
            # A component is suitable for any set of targets contained
            # in its open neighborhood. Keep all such subsets.
            rest=I
            while rest:
                c=component(rest,rest&-rest)
                seen=sum(bit(j) for j in range(8) if lower[j]&c)
                part=seen
                while part:
                    good|=bit(part)
                    part=(part-1)&seen
                rest^=c
            lows[I&U,touch,good]+=1
    assert all(x!=y and not connected(x^y) for x in ns for y in nt)
    path=[A,mins[0],H,mins[1],B]
    assert all(all(not (x&nbr[j]) for j in bits(x)) for x in path)
    assert all(connected(x^y) for x,y in zip(path,path[1:]))
    print('Vertices per graph:',count,'  closed chain neighborhoods:',len(ns),len(nt))
    print('High and low ideal types:',len(highs),len(lows))
    cases=Counter()
    for (i,w),ni in highs.items():
        for (j,touch,good),nj in lows.items():
            delta=(j&~i)|(i&~j&touch&~w)
            assert not delta&w
            if not delta: key='adjacent'
            elif delta&A and delta&B: key='common upper ideal'
            else:
                assert good&bit(delta)
                key='common lower ideal'
            cases[key]+=ni*nj
    print('Mixed ideal pairs:',dict(cases))
    assert sum(cases.values())==sum(highs.values())*sum(lows.values())
    print('Checks passed.')
if __name__=='__main__': check()
