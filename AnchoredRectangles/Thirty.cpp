// Two-direction lower bounds for lower-left anchored rectangles.
// clang++ -O3 -std=c++17 Thirty.cpp -o two && ./two
// See Thirty.md for the proof and normalization.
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
 I p=(w-v)*(U-c-((S*j)%(2*(j-1))!=0));
 I a=v*c+w*d-p, b=U*(v+w)-2*(v*c+w*d)+p;
 assert(a>0);
 Wide denom=4*a;
 Wide numer=denom*(v*c+w*d)-Wide(min(0LL,b))*min(0LL,b);
 I ans=(I)(numer/denom);
 
 int a0=pick[j][k];
 return min(ans,min(v*neg[j][a0]+w*P[k][a0],v*thresh(a0)+w*F[k]));
}

// Crossing boxes, only used at size 30.
constexpr I d=6200000, ell=4000000;
I discount[100],gain[100],low[100];
void init(){
 for(int j=4;j<=12;j++){
   I c=F[j-1];
   gain[j]=S/(2*j*(j-1));
   discount[j]=(d+j-1)/j+(d*d+4*c-1)/(4*c);
   low[j]=(ell+j-1)/j+(ell*ell+4*c-1)/(4*c);
   assert(discount[j]>=low[j] && P[j][0]>=F[j]);
   assert(P[j][4]>=P[j][0] && P[j][4]<=S);
   assert(discount[j]<2000000);
 }
}
bool useCrossing;
I cross(I v,I h,I ol,I oh,I lam,int &a,I nul,bool boundary){
 I cost[2][8], best=INF;
 int size[2][8];
 // Modes 0..4 are multi, shared, separated, adjusted multi and
 // compensated single. Mode 5 lies outside 4..12, mode 6 is
 // unrestricted ordinary, mode 7 has lost a partner of count >=4.
 for(int i=0;i<2;i++){
  I t=(i?h:v);
  for(int z=0;z<8;z++)cost[i][z]=INF;
  for(int j=1;j<N;j++){
    auto upd=[&](int k,I val,int b=0){if(val<cost[i][k]){cost[i][k]=val;size[i][k]=j+b;}};
    I u=t*F[j]+lam*S*j;
    upd(6,u);
    if(j<4||j>12){
     upd(5,u);
    }else{
      upd(0,u+t*(P[j][0]-F[j]));
      upd(1,u+gain[j]*max(0LL,t-oh));
      upd(2,u-t*discount[j]+d*ol);
      upd(3,u+t*(P[j][4]-F[j]));
      upd(4,u-low[j]*min(t,oh));
      upd(7,u-t*discount[j]+2*nul,4);
    }
  }
 }
 auto put=[&](int i,int j,I delta){
    I val=cost[0][i]+cost[1][j]+delta;
    if(val<best){best=val; a=size[0][i]+size[1][j]+(boundary?2:0);}
 };
 put(5,6,0);put(6,5,0);put(0,0,0);put(1,1,0);put(2,2,0);
 put(3,4,0);put(4,3,0);put(0,2,-d*ol/10);put(2,0,-d*ol/10);
 if(boundary)best+=nul;
 // A broken interior pair pays for each discounted coefficient separately.
 for(int i=0;i<2;i++) {
    I val=cost[i][7]+cost[1-i][6];
    if(val<best){
      best=val;a=size[i][7]+size[1-i][6];
    }
 }
 I both=cost[0][7]+cost[1][7];
 if(both<best){best=both; a=size[0][7]+size[1][7];}
 return best;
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
#ifdef CHECK_ENUM
   I av=INF,ah=INF;
   for(int u=1;u<N;u++){
       av=min(av,F[u]*v+lam*S*u);
       ah=min(ah,F[u]*h+lam*S*u);
   }
   assert(base==av+ah);
#endif
   I bestedge=base;
   if((!p||i==L)&&!(!p&&i==L)){
    bestedge=min(base+nullcost,!p?tweak(v,h,lam,sz):tweak(h,v,lam,sz));
   }
   if(useCrossing){
     I o=max(0LL,x[L-i]-z[L-p])*max(0LL,x[p]-z[i])/S;
     I oh=((z[L-i]-x[L-p])*(z[p]-x[i])+S-1)/S;
     o=max(0LL,min(min(v,h),o));
     int newsize=0;
     I crosscost=cross(v,h,o,oh,lam,newsize,nullcost,(!p||i==L));
     // An ordinary interior pair can result from a merge.
     if(p&&i<L){bestedge=min(base+nullcost,crosscost);sz=newsize;}
     else if(crosscost<bestedge){bestedge=crosscost;sz=newsize;}
   }
   I cost=D[p]+bestedge-(correction+fac-1)/fac;
   if(!p&&i==L){
     // A single remaining edge owes at least one omitted pair.
     // The nonpositive adjustment also covers a surviving nested pair.
     cost+=nullcost+min(0LL,tweak(v,h,lam,sz)-base);
   }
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
     P[n][a]=min(P[n][a],b-((m+1)*b-S+19999)/20000);
   }
   if(n<=MAXJ){
     I low=F[n-1],t=max(0LL,2*low-S+dval(a));
     neg[n][a]=low-(t*t+4*low-1)/(4*low);
     for(int m=2;m<=N;m++){
       I b=F[n-m];
       neg[n][a]=min(neg[n][a],b-((m+1)*b-S+dval(a)+19999)/20000);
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
  for(int d=0;d<=L+(n==30?2:0);d++){
   // At size 30, both proofs are checked at both transition indices.
   int first=14*H/10, last=26*H/10;
   int t=d==L+1 ? first : d==L+2 ? last :
       (2*H+d<=L ? 2*H+d : L-d);
   useCrossing=(n==30 && d<=L && first<=t && t<=last);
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
 H=74;
 int L=0;
 z[0]=x[0]=S;
 while(z[L]*20000>S){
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
  else {if(n==30)init();solve(n,L);}
  I raw=n==2?3*S/4:min(P[n][0],single(n,0));
  if(n<=12){
    if(n>=3)assert(P[n][0]>=(S*(n+1)+2*n-1)/(2*n));
    F[n]=S*(n+1)/(2*n);
  }else F[n]=raw;
  // These two rows use the independent sharp theorems.
  if(n==13||n==14)F[n]=S*(n+1)/(2*n);
  assert(F[n]<=F[n-1] && F[n]>=S/2);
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
