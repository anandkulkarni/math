"""Exact enclosures for the two test families. Run with Python 3."""
from fractions import Fraction as F
def logpair(x):
    v=(x-1)/(x+1)
    lower=sum(2*v**i/i for i in range(1,82,2))
    return lower,lower+2*v**83/(83*(1-v**2))
def check(k,a,x,ceiling):
    k,a,x,ceiling=map(F,(k,a,x,ceiling))
    lo,hi=logpair(x)
    cap=(F(3,2)-2*a-k*(1-2*a)**2/2)/(1-a)**2
    cost=(hi+(x-1/x)/2)/(1+lo)
    perf=a-a*a/2+(1-a)**2/(1+lo)
    if not (0<a<F(1,2) and 0<=k<=1 and 1<lo and 1<cost<cap and perf<ceiling):
        raise ArithmeticError(k)
    print('K',k,'tower slack at least',float(cap-cost),'ratio at most (rounded)',float(perf))
check('.33','.14735','5.05371','.413967')
check('.40','.17030','5.13609','.416925')
check('.50','.19805','5.24490','.420464')
check('1','.28530','5.67257','.431321')
R=F(24,5)
b=(R+1/R)/2
k=F(33,100)
q=1+k
lo,hi=logpair(R)
bl=k-(b*hi-R+1)/2
bh=k-(b*lo-R+1)/2
small=bl**2/(q+bl)
large=bh**2/(q+bh)
top=(b-F(1,2)+k/2-small)/(1+1/R+b*lo)
bot=(b-F(1,2)+k/2-large)/(1+1/R+b*hi)
if not (F('.26596215')<bl<bh<F('.26596216') and F('.04432176')<small<large<F('.04432177')
        and F('.41368296')<bot<top<F('.41368297')):
    raise ArithmeticError('fixed')
print('Fixed ratio ceiling (rounded)',float(top))
