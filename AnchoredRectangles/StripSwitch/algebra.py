"""Optional SymPy verification of identities used in StripSwitch.

Checks algebra only, separate from the sign estimates in switchcheck.py.
"""
import sympy as S
n=0
def eq(lhs,rhs):
    global n
    z=S.factor(lhs-rhs)
    if z!=0:raise ArithmeticError(z)
    n+=1
x,X,y,Y,z,w,k,b,s,c,t,R,H=S.symbols('x X y Y z w k b s c t R H',positive=True)
q=1+k
def cost(x,X):
    return (1-x/X)*((x*X+1/(x*X))/2-b)
# Sections 4-6
eq((x+1/X)*(X-1/X-x+1/x)/2,(1+(x*X+1/(x*X))/2)*(1-x/X))
eq((x+1/X)**2/2,(1+(x*X+1/(x*X))/2)*x/X)
I=b*S.log(X/x)-(X**2-X**-2-x**2+x**-2)/4
eq(X/x*(I+cost(x,X)),b*(X/x*S.log(X/x)-X/x+1)-(x*X+1/(x*X))*(X/x-1)**2/4)
eq(cost(x,y)+cost(y,X)-cost(x,X),(1-x/y)*(1-y/X)*((y*X+1/(x*y))/2-b))
# Section 8: actual complement integral and comparison after dropping factors
Z,v=S.symbols('Z v',positive=True)
c0=(1-k)*Z+s
r=X-1/X
l=x-1/x
h=x+1/X
charge=S.integrate((h-(v-c0)/k)/2,(v,l,r))
dx=X-x
eq(charge,(r-l)/(2*k)*(q/X+(1-k)*(Z-X)+s+(r-l)/2-k*dx))
J=2*(1+b)-q/k
B=1/(2*k)-1
proposed=dx/2*((J-q/(k*x*X))/X-(1/k-1)*(Z-X)-s/k-B*dx)
eq(proposed-((1+b)*dx/X-charge),dx/(2*k*x*X)*((1-k)*(Z-X)+s+dx*(1-k+1/(2*x*X))))
# Sections 9-11
d=h*(r-c0-k*h/2)/2
eq(S.diff(cost(x,X),x,2),-1+1/(x**3*X))
eq(S.diff(cost(x,X),X,2),((2*b*x+1/x)*X-3)/X**4)
eq(S.diff(cost(x,X)-d,X),-((2*b+q)*x+1/x+c0)/(2*X**2)-k/(2*X**3))
eq(S.diff((r-c0)**2/(4*k),X,2),(X**4+2*X*c0+3)/(2*k*X**4))
eq((r-c0)**2/(4*k)-d,(r-c0-k*h)**2/(4*k))
# Sections 13-16
U,V,px,py,hx,hy,eta,beta=S.symbols('U V px py hx hy eta beta',positive=True)
w=U/V
c=(w+1/w)/2
L=U+V
G=L/(2*U*V)
eq(G*L,1+c)
p=px+py
P=px-py
a=1-px-U
e=1-py-V
Q=a-e
h=a+e
lam=q/(q+beta)
m=lam*(q-beta)
eq(2*beta*(1-1/G),2*beta*(c-1+p+h)/(1+c))
eq(U-V/z-(1-k)*(1-px)-k*t-q*py+V-U/z-(1-k)*(1-py)-k*t-q*px,
   (k-beta)*L+2*beta-(q+beta)*p-(1-k+beta)*h-L/z-2*k*t)
eq(lam*(q*(py/U+px/V)+beta*(py/V+px/U)),G*(q*p-m*P*(P+Q)/L))
eq(eta*(a/(1-px)+e/(1-py))-eta*G*h,
   eta*P*Q/(2*(1-px)*(1-py))-eta*h/2*(a/(U*(1-px))+e/(V*(1-py))))
eq(lam*(beta-q*py/U-q/(2*w*z))+lam*beta/V*((beta*U*(1-1/z)/q-py)/w-V/z),
   beta-q*py/U-lam*(q/(2*w)+beta+beta**2/q)/z)
eq(lam*(beta-q*py/U-q/(2*w*z))+lam*beta/V*(beta*U*(1-1/z)/q-py-V/z),
   lam*((1+beta*w/q)*(beta-q*py/U)-(q/(2*w)+beta+beta**2*w/q)/z))
# Sections 21-22: interpolation target and normalization
a,C=S.symbols('a C',positive=True)
b=(R+1/R)/2
I=b*S.log(t)-(R-1/R-R/t**2+t**2/R)/4
F=4*R*t**2*I-2*(t-1)**2*(R**2-t)-2*C*(t-1)**3
for i in range(3):eq(S.diff(F,t,i).subs(t,1),0)
eq(S.diff(F,t,4),-4*(R**2+1)/t**2-24)
X=a*S.sqrt(R)
x=S.sqrt(R)/t
L=C*(t-1)**3*a**2+t*(-(t-1)**2*(a-1)+(R**2-t**2+t-1)*(a-1)**2+R**2*(a-1)**3)
eq(2*t**2*X**2*(I+cost(x,X)),L+a**2*F/2)
T=x+1/X
eq(2*t**2*X**2*T/2*(k*X-1/X-k*T/2),(R*a+t)*t*(k*R*a**2-1)-k*(R*a+t)**2/2)
eq(2*t**2*X**2*eta*(X-x)/X,2*eta*R*t*a*(t*a-1))
print(n,'symbolic identities checked with SymPy',S.__version__)
