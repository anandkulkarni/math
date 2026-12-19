"""Optional exhaustive test on the quartered coordinate list 0,1/3,2/3,1."""
from packing import *
from itertools import product
from hashlib import sha256
grid=list(product([F(i,3) for i in range(4)],repeat=2))
digest=sha256()
minimum=one
count=0
for mask in range(32768):
    P=[origin]+[p for i,p in enumerate(grid[1:]) if mask>>i&1]
    rects=solve(P)
    # A second check using the nine open cells of this grid.
    cells=set()
    for x,y,X,Y in rects:
        for val in (x,y,X,Y):require((3*val).denominator==1)
        for i in range(int(3*x),int(3*X)):
            for j in range(int(3*y),int(3*Y)):
                require((i,j) not in cells)
                cells.add((i,j))
    total=F(len(cells),9)
    require(total==area(rects) and total>=target)
    minimum=min(minimum,total)
    digest.update(str(rects).encode())
    count+=1
print('Inputs checked',count,'minimum area',minimum)
print('SHA-256 of ordered Python rectangle representations',digest.hexdigest())
