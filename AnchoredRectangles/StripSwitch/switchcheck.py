"""StripSwitch exact rational certificate. Here K is the paper slope k, and k is kappa."""
from fractions import Fraction as F
from math import comb, factorial
R=F(24,5)
k=1/R
b=(R+k)/2
K=F(33,100)
q=1+K
beta=F(266000,10**6)
lam=F(825,1000)
eta=F(62,100)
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
nu=q+beta
D0=1-K+beta
lo=loglo(R)
hi=loghi(R)
B=b*lo-R+1
delta=B+b-1
alpha=1+b
num=b-F(1,2)+K/2-lam*beta**2/q
check('sum',lo>r(1.5686159179),hi<r(1.5686159180),B>r(.128075694),b*hi-R+1<r(.128075695),
 num/(1+k+b*hi)>r(.41376702),num/(1+k+b*lo)<r(.41376703))
check('density',2*K<1,alpha-2*beta>K,lam==F(33,40),q==5*beta,nu==6*beta)
check('sides',alpha*loghi(1/(1-K))<delta,K/q<r(.249),
 2*(alpha-2*beta)-2*K*r(.249)>alpha,2*alpha+r(.747)<12*(1-K),
 r(.498)*K<min((alpha-2*beta)/12,delta))
J=2*alpha-q/K
B0=1/(2*K)-1
T=r(3.15)
check('inside',2*(R+2)<=6*b,(K*T-1/T)**2/(4*K)<delta)
check('postcut',J/R<1,B0>0,J**2/(8*B0)<r(2.16),(J-2*eta)**2/(8*B0)<r(.735),
 B0<1/(2*K),-1+1/R**2+K/2<0)
check('credit derivative',2*J*R>3*q/K,
 q*(J-q/(K*R))/(4*K*B0*R**2)<lam*beta,q/R**2<lam*beta)
for y,target in [(R,r(.62)),(T*T,0)]:
 check('credit endpoints',K*J-q/y-lam*(beta*y-q/2)<target,
       (J-q/(K*y))**2/(8*B0)-lam*(beta*y-q/2)<target)
check('curvature',r(2.5)-1/r(2.5)<(1-K)*T,K*r(1.8)**2>1,2*b*r(2.191)+r(1.8)<r(2.5)**3,1+B0==1/(2*K))
a0=J-(1-K)+q/K*r(.18)**2
a1=r(5.37)+q/K*r(.36)
check('crossing',R<r(2.191)**2,(1-K)*T>r(2.191)-1/r(2.191),
 (2*b+q)*K>1,((2*b+q)*K+1)**2>r(5.37)**2*K,
 a0**4/(16*a1**2*8*B0)<r(.012),K*T*T>1,beta*T*T>q,
 (K*T-q/T-K*r(2.191))>r(-.12),r(.12)**2/(4*K)<r(.012),
 ((K-beta)*5-F(1,5))**2/(4*K)<r(.12),K*(r(2.191)+F(1,5))**2/4<r(.48))
A=R*K
check('suffix',loghi(A)<1,
 b*loghi(A)/2-(R-k-R/A+k*A)/4<r(.32)*K,(K*R-1)**2/(4*K)<r(.35),
 lam*(beta-q/(2*T*T))<eta*(T-r(2.191))/T,r(2.19)**2<R,r(2.19)*T*eta>lam*q)
old=F(5,6)
D=F(1,100)
check('distance',b>r(2.47),eta<1-K,eta*2/(2+r(1.41))**2<r(.12),
 K>beta,K-beta+r(.003)<B,r(.88)>r(2.47)*K,old*q>1,
 old*(q/2+beta+beta**2/q)-1<-r(.17),q/2+beta<1,
 (1+K/2-r(.128)-beta+r(.003)+r(.04))**2<1-K,old*(1-D)==lam,D*beta<r(.003))
a=1-K
e=2*(r(.128)+beta-1-K/2-r(.003))-r(2.47)*K
g=1+2*K*(r(2.504)+r(.17))
h=-r(2.47)*K
check('cubic',a==r(.67),3*a+e==-r(.3531),3*a+2*e+g==r(.04864),
 a+e+g+h==r(.25664),r(.3531)**2<4*a*r(.04864))
m=old*(q-beta)
u=(1-K)*F(2,3)
check('two sides',B>2*(K-beta),1>D0>1-K,D0-r(.12)>r(2.47)*K,
 1/u<r(2.24),(r(2.24)+1/r(2.24))/2<r(1.35),m>eta,m<4*eta*u,1-K-eta==r(.05),
 2*beta/((1-K)*F(5,3))<r(.48),old*(q+2*beta+2*beta**2/q)-1<r(.65),
 eta*F(5,4)<D0-r(.05), D0-r(.48)==r(.456))
prev=F(1)
for x in map(r,[1.45,1.7,1.9,2.1,2.24]):
 check('interval',b+1-r(3.12)+min(0,r(.456)*prev/K-r(3.12))*((x+1/x)/2-1)>r(.20))
 prev=x
check('bootstrap',2*D*beta==r(.00532),r(.00532)/r(.05)==r(.1064),r(2.35)*F(3,5)*r(.00532)<r(.0076),
 r(.20)/r(.0076)>26,r(.0076)/(r(.456)-r(3.12)/26)<r(.023),
 r(2.023)*r(.00532)/r(1.8936)<r(.0057),b+1-r(3.12)>67*r(.0057),
 b+r(.17)>r(2.47)*r(1.023),B-K+beta-r(.003)-r(2.47)*r(.023)/67>r(.04),
 B-r(2.47)*r(.023)/67>r(.04),r(.0057)+(r(.34)+2*K*r(2.023))/67<r(.04),
 r(.34)+2*K==1)
cap=r(.00532)
check('trimming',cap*20==r(.1064),cap*F(3,2)<K*r(.05),(1-K)**2/(4*K)>r(.34),
 r(.34)*r(.05)>cap*(alpha/r(.446)+r(.006)/r(.05)-r(.34)*20),
 (r(.1675)*r(.27))**2*F(2,3)*r(.27)>(cap*(alpha+r(.006)/K))**2)
p=F(1,3)
check('strips',1-r(.1564)-(1-r(.3192))*p>r(.616),cap/r(.616)<r(.009),
 r(.8436)>2*p,r(.1596)>r(.587)/4,r(.4218)-r(.414)-r(.587)*r(.018)/4>r(.005),
 r(.005)>r(.012)*r(.414),r(.414)>num/(1+k+b*lo)>r(.413),
 1-r(.1564)-r(.009)-(1-r(.3192))*p>(1-K)*(1-p))
check('middle',F(2718,1000)<sum(F(1,1)/factorial(j) for j in range(8)),
 cap/r(2.718)<r(.0443)**2,alpha*r(.0443)<r(.156),
 r(.156)**2<4*(r(.335)/3)*(r(.2)-r(.335)/3-r(.033)),
 r(.012)/r(.0443)>r(.27),r(.27)/r(1.27)*r(.033)>r(.006))
check('polynomials',K*R>1,(K-1/R)**2/(4*K)<=lam*beta**2/(2*q),
 beta*R*r(1.02)**2<=q,(K-beta)*T**2<=1,R/K<4**2,R*K<r(1.26)**2,
 R*r(1.438)**2>T**2,R*r(1.437)**2<T**2,R*r(2.283)**2>25,
 R*r(2.282)**2<25,C(r(1.5))>=1,R*R-r(1.5)**2+r(1.5)-1>1)
check('suffix curvature', -1+K/2+(1+6*r(0.735))/R**2<0)
print('Scalar checks',checks)
print('Ratio to displayed precision',float(num/(1+k+b*hi)))
run()
