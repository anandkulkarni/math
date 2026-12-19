"""Uniform endpoint rational certificate. Here K is the paper slope k, and k is kappa."""
from fractions import Fraction as F
from math import comb
R=F(24,5)
k=1/R
b=(R+k)/2
K=F(33,100)
q=1+K
beta=F(265900,10**6)
lam=F(5,6)
eta=F(65,100)
def loglo(t):
 v=(t-1)/(t+1)
 return sum(2*v**i/i for i in range(1,82,2))
def C(t):
 I=b*loglo(t)-(R-k-R/t**2+k*t**2)/4
 return int(100000*(2*R*t*t*I-(t-1)**2*(R*R-t))/(t-1)**3)*F(1,100000)
def E(t,a,c):
 # 2 t^2 Z^2 E
 s=a-1;D=t-1
 return c*D**3*a*a+t*(-D*D*s+(R**2-t*t+t-1)*s*s+R**2*s**3)
def cost(i,t,a):
 # 2 t^2 Z^2 times desired lower bound
 Z=R*a*a
 G=(K*Z-1)**2/(4*K)
 if i==0:return 0
 if i==1:return 2*t*t*(G-lam*beta**2*Z**2/(2*q))
 if i==2:return 2*t*t*(G-lam*(beta*Z-q/2))
 if i==4:return t*t*(K*Z-1)**2/(2*K)-2*t*t*F(35,100)-2*eta*R*t*a*(t*a-1)
 if i==5:return (R*a+t)*t*(K*Z-1)-K*(R*a+t)**2/2+2*t*t*((F(12,1000)-lam*beta)*Z+lam*q/2)
 if i==6:return 2*t*t*Z*F(12,100)
 if i==7:return 2*t*t*Z*F(48,100)
def coef(values):
 n=len(values)
 result=[0]*n
 for i,y in enumerate(values):
    tmp=[F(y)]
    for j in range(n):
        if i==j:continue
        tmp=[(a-j*b)/(i-j) for a,b in zip([0]+tmp,tmp+[0])]
    result=[a+b for a,b in zip(result,tmp)]
 return result
def bern(v):
 n=len(v)-1
 return [sum(F(comb(i,j),comb(n,j))*v[j] for j in range(i+1)) for i in range(n+1)]
def patch(i,l,r,a,b,c):
 st=[]
 for j in range(4):
    t=l+(r-l)*j
    y=coef([E(t,a+b*m,c)-cost(i,t,a+b*m) for m in range(5)])
    st.append(y if i in (5,7) else bern(y))
 return [v for row in zip(*st) for v in bern(coef(row))]
def run():
 for i,A,B in [(0,1000,1438),(1,1000,1020),(2,1020,1438),(4,1000,1438),(5,1437,1437),(6,1437,2283),(7,2282,2282)]:
    mn=F(1000);cnt=0;bad=[]
    step=50 if i in [5] else 10
    for j in range(step,40*step//10):
        l=F(j,step);r=l+F(1,step)
        if i==4 and l>=F(126,100):break
        if i==0 and r<=F(3,2):continue
        c=C(r)
        if not c>0:raise ArithmeticError(c)
        if i==4:r=min(r,F(126,100))
        for h in range(A,max(A+1,B),50):
            a=F(h,1000);w=F(min(50,B-h),1000) if i not in (5,7) else F(1)
            vals=patch(i,l,r,a,w,c)
            cnt+=len(vals)
            if min(vals)<mn:mn=min(vals);pos=(l,a)
            if min(vals)<0:bad.append((float(l),float(a)))
    if bad:raise ArithmeticError(i,bad[:3])
    print('Test',i,'coefficients',cnt,'minimum',mn,flush=True)
def r(x): return F(str(x))
def loghi(t):
 v=(t-1)/(t+1)
 return loglo(t)+2*v**83/(83*(1-v*v))
checks=0
def check(group,*tests):
 global checks
 if not all(tests):raise ArithmeticError(group,[i for i,v in enumerate(tests) if not v])
 checks+=len(tests)
u=r(.266)
lu=q/(q+beta)
check('range',lam==q/(q+u),lu<r(.834),r(.26596215)>beta,r(.26596216)<u)
check('tail',beta*r(3.15)**2>q,(K-beta)*r(3.15)**2<1,
 ((K-beta)*5-r(.2))**2/(4*K)<r(.12),(K-1/R)**2/(4*K)<lam*beta**2/(2*q))
J=2*(1+b)-q/K
B0=1/(2*K)-1
check('derivative',q*(J-q/(K*R))/(4*K*B0*R**2)<lam*beta,q/R**2<lam*beta)
for y,target in [(R,r(.61)),(r(3.15)**2,0)]:
 check('credit',K*J-q/y-lam*(beta*y-q/2)<target,(J-q/(K*y))**2/(8*B0)-lam*(beta*y-q/2)<target)
check('right',K-beta<r(.128), (1+K/2-r(.128)-beta)**2<1-K,lu*(q/2+u+u**2/q)-1<-r(.17))
a=1-K
e=2*(r(.128)+beta-1-K/2)-r(2.38)*K
g=1+2*K*(b+r(.17))
h=-r(2.38)*K
check('cubic',a+e+g+h>0,(3*a+e)**2<4*a*(3*a+2*e+g))
D=1-K+beta
check('two',D-r(.12)>r(2.38)*K,lam*(q-u)>eta,lu*(q-beta)<4*eta*(1-K)*F(2,3),
 lu*(q+2*u+2*u**2/q)-1<r(.65),(D-r(.48))*r(1.5)/K>2)
print('Supplemental scalar checks',checks)
run()
