// A finite certificate for 31 lower-left anchored rectangles.
// See ThirtyOne.md, TwentyNine.md and Thirty.md for definitions and proof.
// clang++ -O3 -std=c++17 ThirtyOne.cpp -o verify && ./verify
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <cstdlib>
using namespace std;
using I=long long;
constexpr I S=100000000, INF=1LL<<60;
constexpr int M=5000;
namespace inner {
I x[M],z[M],F[100],D[M],da[M];int idx[100],len,N;
I H;
I neg[100][100], negM[100][100];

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
constexpr int RHO[]={0,5,10,12,14,16,18,20,22,24,26,28,30,35,40,50,60,80,100};
constexpr int R=sizeof(RHO)/sizeof(int);
constexpr int JMIN=4,JMAX=10;
// Expected output. Used to choose supports and checked after each size.
const I fixedF[100]={0,100000000,75000000,66666666,62500000,60000000,58333333,57142857,56250000,55555555,55000000,54545454,54166666,53846153,53571428,53010184,52681928,52383820,52139446,51906163,51659617,51421688,51194777,50997339,50816758,50659373,50508563,50362781,50217030,50077378,50015872};
I MM[100][20][R],SM[100][20][R];
const I r=7*S/16;
I M_alpha(int j,int a){return a>=0?negM[j][a]:P[j][-a];}
I S_alpha(int j,I c,I lo,I hi){
 // min over z in [lo,hi] and u in [0,1] of single fraction minus c u
 I f=F[j-1],g=2*f+c-S;
 I ans=f;
 if(g*S<2*f*lo){ans=min(ans,f+lo*(f*lo/S-g)/S-2);}
 else if(g*S>2*f*hi){ans=min(ans,f+hi*(f*hi/S-g)/S-2);}
 else ans=min(ans,f-(g*g+4*f-1)/(4*f));
 return ans;
}
I proxy(int,int j){return max(13,min(20,2*j+5));}
I shift(I a,I lo,I hi){
 I c=1000000*a;
 return c>=0? c*lo/S : -((-c*hi+S-1)/S);
}
void MMadd(int k,int j,I B,I lo,I hi){
 I alpha=-1,beta=-1,score=-1;
 int t=proxy(k,j);
 for(int a=-13;a<=13;a++){
   I u=M_alpha(j,a),v=min(S,B+shift(a,lo,hi));
   if(u<r || v<fixedF[k])continue;
   I sc=u*t+100*v;
   if(sc>score){alpha=u;beta=v;score=sc;}
 }
 assert(alpha>=r && beta>=fixedF[k]);
 for(int p=0;p<R;p++)MM[k][j][p]=min(MM[k][j][p],alpha*RHO[p]+100*beta);
}
void SMadd(int k,int j,I B,I lo,I hi,I zl,I zh){
 if(zl>70000000)return;zh=min(zh,70000000LL); I alpha=-1,beta=-1,score=-1;
 int t=proxy(k,j);
 for(int a=-25;a<=25;a++){
   I c=a*1000000;
   if(c*S>r*(S-zh))break;
   I u=S_alpha(j,c,zl,zh),v=min(S,B+shift(a,lo,hi));
   if(u<r || v<fixedF[k])continue;
   I sc=u*t+100*v;
   if(sc>score){alpha=u;beta=v;score=sc;}
 }
 assert(alpha>=r && beta>=fixedF[k]);
 for(int p=0;p<R;p++)SM[k][j][p]=min(SM[k][j][p],alpha*RHO[p]+100*beta);
}
void start(int k){
 I smallA=S;
 for(int m=2;m<k;m++){
  I f=F[k-m];smallA=min(smallA,f-((m+1)*f-S+19999)/20000);
 }
 for(int j=JMIN;j<=JMAX;j++) {
   for(int p=0;p<R;p++)SM[k][j][p]=MM[k][j][p]=F[j]*RHO[p]+100*(smallA+4000000);
   SMadd(k,j,smallA,0,S/20000,0,70000000);
   MMadd(k,j,smallA,0,S/20000);
 }
}
void record(int k,int t,I best,I lam){
 I lo=x[t+1],hi=z[t-1],fac=8*H*H;
 I Ahi=z[t],nul=S*(lam-(5*S+fac-1)/fac);
 for(int j=JMIN;j<=JMAX;j++)MMadd(k,j,best,lo,hi);
 // If the first edge goes away, at least j-1 vertical and one horizontal units are lost.
 for(int j=JMIN;j<=JMAX;j++)SMadd(k,j,best+(j-2)*nul/(2*S),lo,hi,0,70000000);
 if(best>F[k-2]+2000000){
   for(int j=JMIN;j<=JMAX;j++)SMadd(k,j,best,lo,hi,0,70000000);
   return;
 }
 assert(opt(t,lam)==best);
 for(int q=1;q<=t;q++){
    I v=max(0LL,x[t-q]-Ahi)*(S-z[q])/S;
    I w=max(0LL,S-Ahi)*(S-z[q])/S;
    I correction=(z[t-q]+S)*S+8*Ahi*z[q];
    I base=D[t-q]-(correction+fac-1)/fac+(q==t?2*nul:0);
    I edge=INF;
    for(int i=N-1;i>=JMIN-1;i--){
     for(int l=i;l<N;l++){
       I cost=(pick[i][l]>=0?paircost(v,w,i,l):F[i]*v+F[l]*w)+lam*S*(i+l);
       edge=min(edge,cost);
     }
     if(i+1<=JMAX) {
       I b=max(best,(base+edge)/(2*S));
       SMadd(k,i+1,b,lo,hi,(q==t?0:x[q+1]),z[q-1]);
     }
    }
 }
}
void solve(int n,I L){
 N=n-1;
 const int hiAlpha=LMAX;
 for(int a=0;a<=hiAlpha;a++){
   P[n][a]=S;
   for(int m=2;m<=N;m++){
     I b=F[n-m];
     P[n][a]=min(P[n][a],b-((m+1)*b-S+19999)/20000);
   }
   if(n<=MAXJ){
     I low=F[n-1],t=max(0LL,2*low-S+dval(a));
     neg[n][a]=low-(t*t+4*low-1)/(4*low); negM[n][a]=S;
     for(int m=2;m<=N;m++){
       I b=F[n-m];
       negM[n][a]=min(negM[n][a],b-((m+1)*b-S+dval(a)+19999)/20000); neg[n][a]=min(neg[n][a],negM[n][a]);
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
   int t=2*H+d<=L ? 2*H+d : L-d;
   I target=0;
   I pf[LMAX+1],nf[LMAX+1];
   for(int a=0;a<=hiAlpha;a++){
    pf[a]=cval(a)*x[t]/S-(cval(a)*z[t]+8*H*H*S-1)/(8*H*H*S);
    nf[a]=(dval(a)*z[t]+S-1)/S;
    target=max(target,P[n][a]-pf[a]);
    if(n<=MAXJ)target=max(target,neg[n][a]+nf[a]);
   }
   if(n>=12) {
      if(t<H/3){
          // Here the origin alone exceeds all coarse targets, including
          // those used to seed the two sampled support tables.
          assert(x[t]-(2+5*N)*S/(8*H*H)-2>=target);
          assert(x[t+1]>=F[n-2]+4000000);
          continue;
      }
      I want=F[n-2]+(x[t]>S/200?500000:-20000);
      target=max(target,want);
   }
   if(n<12&&x[t]-((2+5*N)*S+8*H*H-1)/(8*H*H)>=target)continue;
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
   assert(best>0);if(n>=12) record(n,t,best,curr);
   for(int a=0;a<=hiAlpha;a++){

      P[n][a]=min(P[n][a],best+pf[a]);
      if(n<=MAXJ){neg[n][a]=min(neg[n][a],best-nf[a]);negM[n][a]=min(negM[n][a],best-nf[a]);}
   }
  }
}
I single(int n,I p){
 I t=max(0LL,2*F[n-1]-S-p);return F[n-1]-(t*t+4*F[n-1]-1)/(4*F[n-1]);
}
void run(){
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
 for(int n=2;n<=28;n++){
  if(n==2)for(int a=0;a<=LMAX;a++)neg[n][a]=single(n,-dval(a));
  else {if(n>=12)start(n);solve(n,L);}
  I raw=n==2?3*S/4:min(P[n][0],single(n,0));
  if(n<=12){
    if(n>=3)assert(P[n][0]>=(S*(n+1)+2*n-1)/(2*n));
    F[n]=S*(n+1)/(2*n);
  }else F[n]=raw;
  // These two rows use the independent sharp theorems.
  if(n==13||n==14)F[n]=S*(n+1)/(2*n);
  assert(F[n]<=F[n-1] && F[n]>=S/2);
  printf("%d %lld %lld %lld ",n,F[n],single(n,0),P[n][0]);
  if(n>=3&&n<=28) for(int j=2;j<=min(MAXJ,n);j++){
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
  assert(F[n]==fixedF[n]);
 }
}
} // namespace inner

namespace outer {
using inner::F;
using inner::P;
using inner::neg;
using inner::pick;
using inner::thresh;
using inner::R;
using inner::RHO;
using inner::MM;
using inner::SM;
using inner::JMIN;
using inner::JMAX;
using inner::Wide;
I x[M],z[M],D[M],da[M],H;
int idx[100],len,N;
constexpr I NUL=15, CC=4, TA=35;
I coeff[100][20][R][2];
I singlequad(I x,I b,I e){ // x=100*ratio
   assert(e>S/2 && b>=S/2);
   I T=x*b+100*e,h=(100-x)*(S-b),a=T-h,g=max(0LL,2*T-S*(100+x)-h);
   assert(a>0);
   return T-(I)((Wide(g)*g+4*a-1)/(4*a));
}
I single2(int j,int k,I x){
   int a=pick[j-1][k-1];
   assert(a>=0);
   I b=F[j-2],e=F[k-2];
   int y=(j==4?19:32);
   assert(2*(y*b+100*e)<=S*(100+y)+(100-y)*(S-b));
   I b2=S/2,e2=F[k-1]+(F[j-1]-b2)*y/100;
   return min({singlequad(x,b,e),singlequad(x,b2,e2),singlequad(x,neg[j-1][a],P[k-1][a]),singlequad(x,thresh(a),F[k-1])});
}
void build(){
 for(int k=12;k<=28;k++)
  for(int j=JMIN;j<=JMAX;j++){
   I y[R];
   for(int p=0;p<R;p++){
     int x=RHO[p];
     y[p]=min({MM[k][j][p],SM[k][j][p],single2(j,k,x),x*70000000LL+100*F[k]});
   }
   for(int p=1;p<R;p++){
     I b=(y[p]-y[p-1])/(RHO[p]-RHO[p-1]);
     I e=(y[p-1]-b*RHO[p-1])/100;
     coeff[k][j][p][0]=b;coeff[k][j][p][1]=e;
     assert(b>=7*S/16 && e>=F[k] && b<=7*S/10 && e<=7*S/10);
   }
  }
}
I nesting(I v,I w,int j,int k){
 I val=INF;
 for(int p=1;p<R;p++)val=min(val,coeff[k][j][p][0]*v+coeff[k][j][p][1]*w);
 return val;
}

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
 if(k>=12 && k<=28 && j>=JMIN && j<=JMAX) return nesting(v,w,j,k);

 return min(ans,min(v*neg[j][a0]+w*P[k][a0],v*thresh(a0)+w*F[k]));
}

// Crossing boxes in the middle interval at size 31.
constexpr I d=7900000,U=81000000,ell=7*(S-U)/16;
I discount[100],gain[100],low[100],hiw[100];
void init(){
 for(int j=4;j<=14;j++){
   I c=F[j-1];
   gain[j]=S/(2*j*(j-1));
   discount[j]=(d+j-1)/j+(d*d+4*c-1)/(4*c);
   I h=ell-CC*1000000;
   low[j]=h/j-(h*h+4*c-1)/(4*c);
   // A conservative upper enclosure. The difference ell*(2*h-ell) is positive.
   assert(ell*(2*h-ell)>0);
   hiw[j]=(ell+j-1)/j-ell*(2*h-ell)/(4*(c+1));
   assert(hiw[j]>0 && hiw[j]<=S/10 && P[j][CC]+low[j]<=S);
   assert(F[j]-discount[j]>=S/2);
   assert(P[j][CC]>=F[j]-discount[j]);
   assert(low[j]>0 && P[j][0]>=S/2);
   assert(P[j][4]>=P[j][0] && P[j][4]<=S);

 }
}
bool useCrossing;
I cross(I v,I h,I ol,I oh,I lam,int &a,I nul,bool boundary){
 I cost[2][10], best=INF;
 int size[2][10];
 // Modes 0..4 are multi, shared, separated, adjusted multi and
 // compensated single. Mode 5 lies outside 4..14, mode 6 is
 // unrestricted ordinary, mode 7 has lost a partner of count >=4.
 for(int i=0;i<2;i++){
  I t=(i?h:v);
  for(int z=0;z<10;z++)cost[i][z]=INF;
  for(int j=1;j<N;j++){
    auto upd=[&](int k,I val,int b=0){if(val<cost[i][k]){cost[i][k]=val;size[i][k]=j+b;}};
    I u=t*F[j]+lam*S*j;
    upd(6,u);
    if(j<4||j>14){
     upd(5,u);
    }else{
      upd(0,u+t*(max(P[j][0],F[j])-F[j]));
      upd(1,t*F[j-1]+lam*S*j);
      I ca=min(0LL,(3*v-7*oh-3)/4),cb=min(0LL,(3*h-7*oh-3)/4);
      upd(8,t*F[j-1]+lam*S*j+ca*(gain[j]+1));
      upd(9,t*F[j-1]+lam*S*j+cb*(gain[j]+1));
      upd(2,u-t*discount[j]+d*ol);
      upd(3,u+t*(P[j][CC]-F[j]));
      upd(4,u+low[j]*t-hiw[j]*oh);
      upd(7,u-t*discount[j]+2*nul,4);
    }
  }
 }
 auto put=[&](int i,int j,I delta){
    I val=cost[0][i]+cost[1][j]+delta;
    if(val<best){best=val;a=size[0][i]+size[1][j]+(boundary?2:0);}
 };
 // Ordinary boundary terms are included in tweak.
 if(!boundary){put(5,6,0);put(6,5,0);}
 put(0,0,0);put(1,1,0);put(8,8,0);put(9,9,0);put(2,2,0);
 put(3,4,0);put(4,3,0);put(0,2,-(d*(S-U)/S)*ol);put(2,0,-(d*(S-U)/S)*ol);
 if(boundary)best+=nul;
 // A broken interior pair pays for each discounted coefficient separately.
 for(int i=0;i<2;i++) {
    I val=cost[i][7]+cost[1-i][6]+nul/2;
    if(val<best){
      best=val;a=size[i][7]+size[1-i][6];
    }
 }
 I both=cost[0][7]+cost[1][7];
 if(both<best){best=both;a=size[0][7]+size[1][7];}
 return best;
}
I tweak(I v,I h,I lam,int &a){
 assert(v<=h);
 I best=INF; I nul=2*S*(lam-(5*S+8*H*H-1)/(8*H*H));
 for(int j=1;j<N;j++){
  I vm=F[j]*v+lam*S*j;

  for(int k=1;k<N;k++){
   I cost=vm+F[k]*h+lam*S*k;

   if(pick[j][k]>=0){
    cost=paircost(v,h,j,k)+lam*S*(j+k);
   }
   if(cost<best){best=cost;a=j+k;}
   I f=vm+F[k]*h+lam*S*k;
   // A boundary whose predecessor was lost. Counts with a special
   // collapse use 35 percent coupling plus the charge for two units.
   I alt=f+nul;
   if(j>=4&&j<=10&&k>=12&&k<=28){
      I gain=nesting(v,h,j,k)-v*F[j]-h*F[k];
      alt+=(gain*TA-99)/100; // downwards for either sign
   }
   if(useCrossing&&alt<best){best=alt;a=j+k+2;}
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
    bestedge=min(base+(useCrossing?(NUL*nullcost)/10:nullcost),!p?tweak(v,h,lam,sz):tweak(h,v,lam,sz));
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
 I target=S;
 for(int m=2;m<=N;m++){
   I b=F[n-m];
   target=min(target,b-((m+1)*b-S+19999)/20000);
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
  for(int d=0;d<=L+2;d++){
   // At size 31, both proofs are checked at both transition indices.
   int first=(16*H+9)/10, last=26*H/10;
   int t=d==L+1 ? first : d==L+2 ? last :
       (2*H+d<=L ? 2*H+d : L-d);
   useCrossing=(d<=L && first<=t && t<=last);
   if(x[t]-((2+5*N)*S+8*H*H-1)/(8*H*H)>=target)continue;
   assert(t>0);
   // Any one lambda certifies its own bound. Starting near the
   // preceding witness and trying other values affects only strength.
   I lo=(5*S+8*H*H-1)/(8*H*H),hi=S/4;if(useCrossing)assert(z[t-1]<=21000000);
   I best=-S,guess=max(lo,curr==0?S/(n*n):curr);
   for(int rep=0;rep<32&&lo<=hi;rep++){
    I v=opt(t,guess);
    if(v>best){best=v;curr=guess;}
    if(best>=50010000||da[t]==0)break;
    if(da[t]>0)lo=guess+1;else hi=guess-1;
    guess=(lo+hi)/2;
   }
   assert(best>0);
   target=min(target,best);
   if(d>L)printf("Additional plain estimate at index %d is %lld\n",t,best);
  }
  I child=F[n-1],g=max(0LL,2*child-S);
  I one=child-(g*g+4*child-1)/(4*child);
  F[n]=min(one,target);
  printf("Size %d, single %lld, multiple %lld, guarantee %lld\n",n,one,target,F[n]);
  assert(F[n]>=S/2 && F[n]<=F[n-1]);
}
void run(){
 build();
 H=108;
 int L=0;
 z[0]=x[0]=S;
 while(z[L]*20000>S){
  x[L+1]=x[L]*H/(H+1);
  z[L+1]=(z[L]*H+H)/(H+1);
  ++L;assert(L<M);
 }
 // Import exactly these last two earlier guarantees from Thirty.cpp.
 F[29]=50077378; F[30]=50015872;
 init();
 solve(31,L);
}
} // namespace outer
int main(){
 inner::run();
 outer::run();
}
