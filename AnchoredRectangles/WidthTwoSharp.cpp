// Integer certificate for the inequalities in WidthTwoSharp.md.
// Compile with a C++17 compiler. No floating point result is trusted.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Z = long long;
constexpr Z O=100000000;
Z nodes;
Z flo(Z a,Z b){assert(b>0);return a/b-(a%b<0);}
Z cei(Z a,Z b){return -flo(-a,b);}
Z dn(Z a,Z b){assert(abs(a)<=6*O && abs(b)<=6*O);return flo(a*b,O);}
Z up(Z a,Z b){assert(abs(a)<=6*O && abs(b)<=6*O);return cei(a*b,O);}
Z root(Z a){
    assert(0<=a && a<=4*O);
    Z t=a*O, r=Z(sqrt(double(t)));
    assert(0<=r && r<=3*O);
    while(r*r<t)++r;
    assert(r*r>=t);
    return r;
}
constexpr int tail=100;
struct Count {int lo,hi;};
Z gap(Z s,int m){
    if(!m)return root(s);
    Z h=O/m;
    return min(O,cei(O,m)+root(up(O-h,s-h)));
}
Z nonfinal(Z s,int m){return m?max(0LL,2*O/(m+1)-s):0;}
Z signedUpper(Z y,Z lo,Z hi){return up(y,y<0?lo:hi);}
Z mesh(Z x,int m){
    if(!m)return dn(x,x);
    if(m==1 || x*m<=O)return O/m;
    return dn(x,x)+dn(O-x,O-x)/(m-1);
}
// n == 0 stands for every n >= tail. Count bounds 0 then mean no cap.
bool certify(int n,Z b,Z B,Z c,Z C,Count M,Count N){
    ++nodes;
    if(c>B)return true;
    b=max(b,c); C=min(C,B);
    if(n){
        if(M.lo+N.lo>=n)return true;
        M.hi=min(M.hi,n-1-N.lo);
        N.hi=min(N.hi,n-1-M.lo);
    }
    Z t=cei(O,n?n:tail), D=O-b-c;
    if(D+2*t<=0)return true;
    Z L=O-B,W=O-C,H=O-b,F=O-c;
    Z l2=dn(L,L),w2=dn(W,W);
    Z pla=dn(c,l2),qla=dn(b,w2),qha=up(B,up(F,F)),ca=dn(L,W);
    Z G=signedUpper(D,dn(b,c),up(B,C))+t;
    if(G<=0)return true;
    // Bound s_p and s_q. Factor c and b, respectively, before interval division.
    Z xp=signedUpper(D,b,B)+up(t,O+up(B,F));
    Z xq=signedUpper(D,c,C)+up(t,O+up(C,H));
    if(n){
        if(!C || !B)return true;
        xp-=((qla+ca)*(M.lo+1)*O)/(Z(n)*(n-1-M.lo)*C);
        xq-=((pla+ca)*(N.lo+1)*O)/(Z(n)*(n-1-N.lo)*B);
    }
    int m=M.hi,l=N.hi;
    if(xp<=0 || xq<=0 || (n && (xp*m<l2 || xq*l<w2)))return true;
    Z sp=min(O,cei(xp*O,l2)),sq=min(O,cei(xq*O,w2));
    Z p=gap(sp,m),q=gap(sq,l),u=O-p,v=O-q;
    Z jp=nonfinal(sp,m),jq=nonfinal(sq,l);
    Z qca=dn(max(0LL,b-C),W),qcb=up(B-c,F),Gc=t-dn(c,c);
    Z G0=max(G-dn(pla,jp)-dn(qla,jq),Gc-dn(qca,jq));
    if(4*u*v>=p*q){
        Z h=0;
        if(n){
            int k=max(1,n-1-M.lo-N.lo);
            h=max(0LL,min({O/5,O/(2*k),u*O/p-O/5,v*O/q-5*O/4}));
        }
        Z value=dn(u,v)+dn(h,dn(p,q));
        if(dn(value,ca)>G0)return true;
    }
    if(l!=1){
        Z loss=0;
        if(!l)loss=root(up(sq,O+up(p,p)));
        else{
            Z a=O+p;
            Z variance=O+up(p,p)-dn(a,a)/l;
            loss=cei(a,l)+root(up(sq-O/l,variance));
        }
        Z e=0;
        if(v>0){
            Z d=dn(v,ca);
            if(G0<=0 || G0<d){
                Z h=G0<=0?0:cei(G0*O,d);
                e=O-max(h,cei(q*O,4*O-3*q));
            }
        }
        Z tau=mesh(e,m);
        Z a=sq-2*(l?max(0LL,2*O/l-sq):0LL);
        Z T=max(G+signedUpper(a,qla,qha)-dn(pla,tau),Gc+signedUpper(a,qca,qcb));
        if(loss<=O/2 && dn(O-2*loss,ca)>T)return true;
    }
    Z width=max(B-b,C-c);
    if(n && max(M.hi-M.lo,N.hi-N.lo)*O>width*8*n){
        if(M.hi-M.lo>=N.hi-N.lo){
            int h=(M.lo+M.hi)/2;
            return certify(n,b,B,c,C,{M.lo,h},N) && certify(n,b,B,c,C,{h+1,M.hi},N);
        }
        int h=(N.lo+N.hi)/2;
        return certify(n,b,B,c,C,M,{N.lo,h}) && certify(n,b,B,c,C,M,{h+1,N.hi});
    }
    if(width<=1){
        printf("FAILED n=%d b=%lld c=%lld m=%d l=%d p=%lld q=%lld\n",n,b,c,m,l,p,q);
        return false;
    }
    if(B-b>=C-c){
        Z h=(b+B)/2;
        return certify(n,b,h,c,C,M,N) && certify(n,h,B,c,C,M,N);
    }
    Z h=(c+C)/2;
    return certify(n,b,B,c,h,M,N) && certify(n,b,B,h,C,M,N);
}
int main(int argc,char**argv){
    int first=argc>1?atoi(argv[1]):0,last=argc>2?atoi(argv[2]):tail-1;
    Z total=0;
    for(int n=first;n<=last;++n){
        if(n==1 || n==2)continue;
        nodes=0;
        Count M=n?Count{1,n-2}:Count{0,0};
        Z end=n?98*O/100:7*O/8;
        if(!certify(n,0,end,0,end,M,M))return 1;
        printf("n=%d OK, %lld nodes\n",n,nodes);fflush(stdout);
        total+=nodes;
    }
    printf("PASS, %lld nodes\n",total);
}
