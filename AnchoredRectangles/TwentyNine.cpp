// Two-direction lower bounds for lower-left anchored rectangles.
// clang++ -O3 -std=c++17 TwentyNine.cpp -o two && ./two
// See TwentyNine.md for the proof and normalization.
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <cstdlib>
using namespace std;
using I=long long;
constexpr I S=100000000, INF=1LL<<60;
constexpr int M=5000;
I x[M],z[M],F[100],D[M],da[M];int idx[100],len,N;
I H;
I neg[100][100];

constexpr int LMAX=13, MAXJ=12;
I P[100][LMAX+1]; int pick[100][100];
I cval(int i) {return 1000000LL*i;}
// Upper bound on -(7/16) log(1-16c/7) by summing a geometric tail.
I dval(int i) {
 I c=cval(i);
 return c+(8*c*c+(7*S-16*c)-1)/(7*S-16*c);
}
I thresh(int i) {return S-(16*cval(i)+6)/7;}
using Wide=__int128;
// v and w are scaled lower bounds on the two nested areas.
I paircost(I v,I w,int j,int k){
 assert(v>=0&&v<=w&&j<=k);
 if(j==1 || !w) return v*F[j]+w*F[k];
 const I U=S;
 I c=F[j-1],d=F[k-1];
 I p=(w-v)*(U-c-(j<=13 && (S*j)%(2*(j-1))!=0));
 I a=v*c+w*d-p, b=U*(v+w)-2*(v*c+w*d)+p;
 assert(a>0);
 Wide denom=4*a;
 Wide numer=denom*(v*c+w*d)-Wide(min(0LL,b))*min(0LL,b);
 I ans=(I)(numer/denom);
 
 int a0=pick[j][k];
 return min(ans,min(v*neg[j][a0]+w*P[k][a0],v*thresh(a0)+w*F[k]));
}
I tweak(I v,I h,I lam,int &a){
 assert(v<=h);
 I best=INF;
 for(int j=1;j<N;j++){
  I vm=F[j]*v+lam*S*j;

  for(int k=1;k<N;k++){
   I cost=vm+F[k]*h+lam*S*k;

   if(pick[j][k]>=0){
    cost=paircost(v,h,j,k)+lam*S*(j+k);
   }
   if(cost<best){best=cost;a=j+k;}
  }
 }
 return best;
}

// Evaluate one choice of multiplier. All arithmetic is in integers.
// D[i] stores twice the adjusted area times S^2. da[i] tracks the
// selected path slope, used only to choose the next trial multiplier.
I opt(int L,I lam){
 I A=x[L],Ahi=z[L];
 I fac=8*H*H;
 assert(lam>= (5*S+fac-1)/fac);
 D[0]=2*(S*A-(S*Ahi+fac-1)/fac-lam*S*N);
 da[0]=-2*N;
 // An originally multi-strip path can collapse to one positive
 // edge on rounding. It then has at least one zero-width edge.
 I nullcost=2*S*(lam-(5*S+fac-1)/fac);
 for(int i=1;i<=L;i++){
  I best=INF,der=0;
  int j=0,k=0;
  I r=x[L-i]-Ahi;
  if(r<0)r=0;
  for(int p=i-1;p>=0;p--){
   I b=S-z[i-p],rh=max(0LL,x[p]-Ahi);
   I v=r*b/S;
   I h=rh*b/S;
   // The two width proxies increase as p runs backwards.
   // On the lower hull of (count,F[count]) each optimum moves right.
   while(j+1<len && (F[idx[j]]-F[idx[j+1]])*v>lam*S*(idx[j+1]-idx[j]))j++;
   while(k+1<len && (F[idx[k]]-F[idx[k+1]])*h>lam*S*(idx[k+1]-idx[k]))k++;
   // Charge the log-rounding error with upper enclosures.
   I correction=(z[L-i]+z[p])*S+8*Ahi*z[i-p];
   int sz=idx[j]+idx[k];
   I base=F[idx[j]]*v+F[idx[k]]*h + lam*S*sz;
   I bestedge=base;
   if((!p||i==L)&&!(!p&&i==L)){
    bestedge=min(base+nullcost,!p?tweak(v,h,lam,sz):tweak(h,v,lam,sz));
   }
   I cost=D[p]+bestedge-(correction+fac-1)/fac;
   if(!p&&i==L)cost+=nullcost+min(0LL,tweak(v,h,lam,sz)-base);
   if(cost<best){best=cost;der=da[p]+sz+((!p&&i==L)?2:0);}
  }
  D[i]=best;da[i]=der;
 }

 return D[L]/(2*S);
}
void solve(int n,I L){
 N=n-1;
 int hiAlpha=n<=26?LMAX:0;
 for(int a=0;a<=hiAlpha;a++){
   P[n][a]=S;
   for(int m=2;m<=N;m++){
     I b=F[n-m];
     P[n][a]=min(P[n][a],b-((m+1)*b-S+499)/500);
   }
   if(n<=MAXJ){
     I low=F[n-1],t=max(0LL,2*low-S+dval(a));
     neg[n][a]=low-(t*t+4*low-1)/(4*low);
     for(int m=2;m<=N;m++){
       I b=F[n-m];
       neg[n][a]=min(neg[n][a],b-((m+1)*b-S+dval(a)+499)/500);
     }
   }
 }
  // Build the lower convex hull over allowable counts 1,...,N-1.
  len=0;
  for(int j=1;j<N;j++){
   while(len>=2){
    int a=idx[len-2],b=idx[len-1];
    if((F[a]-F[b])*(j-b)>(F[b]-F[j])*(b-a))break;
    len--;
   }
   idx[len++]=j;
  }
  I curr=0;
  // Visit 2H,...,L and then 2H-1,...,0.
  assert(L>=2*H);
  for(int d=0;d<=L;d++){
   int t=(2*H+d<=L?2*H+d:L-d);

   I target=0;
   I pf[LMAX+1],nf[LMAX+1];
   for(int a=0;a<=hiAlpha;a++){
    pf[a]=cval(a)*x[t]/S-(cval(a)*z[t]+8*H*H*S-1)/(8*H*H*S);
    nf[a]=(dval(a)*z[t]+S-1)/S;
    target=max(target,P[n][a]-pf[a]);
    if(n<=MAXJ)target=max(target,neg[n][a]+nf[a]);
   }
   if(x[t]-((2+5*N)*S+8*H*H-1)/(8*H*H)>=target)continue;
   assert(t>0);
   // Any one lambda certifies its own bound. Starting near the
   // preceding witness and trying other values affects only strength.
   I lo=(5*S+8*H*H-1)/(8*H*H),hi=S/4;
   I best=-S,guess=max(lo,curr==0?S/(n*n):curr);
   for(int rep=0;rep<32&&lo<=hi;rep++){
    I v=opt(t,guess);
    if(v>best){best=v;curr=guess;}
    if(best>=target||da[t]==0)break;
    if(da[t]>0)lo=guess+1;else hi=guess-1;
    guess=(lo+hi)/2;
   }
   assert(best>0);
   for(int a=0;a<=hiAlpha;a++){
      P[n][a]=min(P[n][a],best+pf[a]);
      if(n<=MAXJ) neg[n][a]=min(neg[n][a],best-nf[a]);
   }
  }
}
I single(int n,I p){
 I t=max(0LL,2*F[n-1]-S-p);return F[n-1]-(t*t+4*F[n-1]-1)/(4*F[n-1]);
}
int main(){
 H=50;
 int L=0;
 z[0]=x[0]=S;
 while(z[L]*500>S){
  x[L+1]=x[L]*H/(H+1);
  z[L+1]=(z[L]*H+H)/(H+1);
  ++L;assert(L<M);
 }

 // The single-strip induction is exact up to 12.
 F[1]=S;
 puts("n   fraction   single   multiple   selected percentage by smaller count");
 for(auto& row:pick)for(auto& r:row)r=-1;
 for(int n=2;n<=30;n++){
  if(n==2)for(int a=0;a<=LMAX;a++)neg[n][a]=single(n,-dval(a));
  else solve(n,L);
  I raw=n==2?F[2]:min(P[n][0],single(n,0));
  if(n<=12){
    if(n>=3)assert(P[n][0]>=(S*(n+1)+2*n-1)/(2*n));
    F[n]=S*(n+1)/(2*n);
  }else F[n]=raw;
  assert(F[n]<=F[n-1]);
  if(n<=29)assert(F[n]>=S/2);
  printf("%d %lld %lld %lld ",n,F[n],single(n,0),P[n][0]);
  if(n>=3&&n<=26) for(int j=2;j<=min(MAXJ,n);j++){
    // Select a valid linear bound before seeing the geometry.
    // The proxy ratio influences strength only.
    I best=0, ratio=63000000LL*j/n;
    for(int a=0;a<=LMAX;a++){
      if(P[n][a]<F[n] || P[n][a]>S || neg[j][a]>S || neg[j][a]<43750000 || thresh(a)<43750000)continue;
      I sc=min(neg[j][a]*ratio+P[n][a]*S,thresh(a)*ratio+F[n]*S);
      if(sc>best){best=sc;pick[j][n]=a;}
    }
    if(j>2) putchar(44);
    printf("%d",pick[j][n]);
  }
  puts("");fflush(stdout);
 }
}
