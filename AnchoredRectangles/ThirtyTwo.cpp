// A proposed certificate for 32 lower-left anchored rectangles.
// Read ThirtyTwo.md for the geometric reductions and proof obligations.
// clang++ -O3 -std=c++17 ThirtyTwo.cpp -o verify && ./verify
// Assertions must be enabled.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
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
I coeff15[20][20][8]; void load15(){
 // Rows from SharpFifteen.txt. Check coefficient bounds including
 // the equal-area estimate used on the two-record boundary.
 const I rows[][10]={
  {2,7,75000000,58317540,0,0,70840000,61325332,75000000,59369422},
  {2,8,75000000,57133333,0,0,71910000,59165758,75000000,57884169},
  {2,9,75000000,56241428,0,0,72960000,57628693,75000000,56809129},
  {2,10,74900000,55539002,0,0,72960000,56664056,75000000,55955672},
  {2,11,74900000,54972068,0,0,72960000,55910094,75000000,55163110},
  {2,12,74900000,54535500,0,0,72960000,55271706,75000000,54555592},
  {3,7,64066666,59987740,68666666,59990000,62999998,61582248,70366527,59369422},
  {3,8,65066666,58323333,69166666,58323333,63786665,59383448,70366527,57884169},
  {3,9,65566666,57121762,69466666,57132857,64546666,57829642,70366527,56809129},
  {3,10,65566666,56240000,69566666,56240000,65279998,56664056,70366527,55955672},
  {3,11,65866666,55528746,69666666,55544487,65279998,55910094,70366527,55163110},
  {3,12,65766666,54987744,69666666,54984147,65279998,55271706,70366527,54555592},
  {4,7,58500000,61333882,63100000,59977068,59624999,61582248,64768157,59369422},
  {4,8,58900000,59583418,63600000,58296490,60259999,59383448,64768157,57884169},
  {4,9,59400000,58281109,63900000,57104585,60864999,57829642,64768157,56809129},
  {4,10,60000000,57119559,64000000,56217319,61439999,56664056,64768157,55955672},
  {4,11,60700000,56234842,64000000,55545555,61439999,55910094,64768157,55163110},
  {4,12,61200000,55431628,64000000,54990000,61439999,55271706,64768157,54555592},
  {5,7,56600000,61772004,60100000,59990000,57600000,61582248,61794620,59369422},
  {5,8,57200000,59583418,60600000,58322953,58144000,59383448,61794620,57884169},
  {5,9,57300000,58305456,60900000,57131048,58656000,57829642,61794620,56809129},
  {5,10,58400000,57112965,61000000,56240000,58656000,56827516,61794620,55955672},
  {5,11,58700000,56219699,61100000,55539246,59136000,55910094,61794620,55163110},
  {5,12,59000000,55449162,61100000,54978906,58656000,55424531,61794620,54555592},
  {6,7,54833333,61784620,58333333,59568996,56249999,61582248,59593418,59369422},
  {6,8,55933333,59576667,58433333,58288418,56733332,59383448,59593418,57884169},
  {6,9,56333333,58308911,58733333,57096513,57183333,57829642,59593418,56809129},
  {6,10,56933333,57128333,58833333,56209247,57183333,56827516,59593418,55955672},
  {6,11,57233333,56236428,58833333,55545555,57599999,55910094,59593418,55163110},
  {6,12,57533333,55449162,58833333,54990000,57183333,55424531,59593418,54555592},
  {7,8,54642857,59583418,57142857,58304387,55725713,59383448,58318911,57884169},
  {7,9,55042857,58308911,57442857,57112482,56131428,57829642,58318911,56809129},
  {7,10,55642857,57113728,57542857,56225216,56131428,56827516,58318911,55955672},
  {7,11,56042857,56212089,57642857,55520680,56502856,55910094,58318911,55163110},
  {7,12,56442857,55411758,57642857,54960340,56131428,55424531,58318911,54555592},
  {8,9,54150000,58308911,56250000,57124761,55342499,57829642,57138333,56809129},
  {8,10,54650000,57128333,56350000,56237495,55342499,56827516,57138333,55955672},
  {8,11,55050000,56231272,56450000,55532959,55679999,55910094,57138333,55163110},
  {8,12,55450000,55409756,56450000,54972619,55342499,55424531,57138333,54555592},
 };
 for(auto &q:rows){
   I j=q[0],k=q[1];
   for(int p=2;p<10;p+=2)if(q[p]){
     assert(q[p]>=43750000 && q[p]<=S && q[p+1]>=S*(k+1)/(2*k) && q[p+1]<=S);
     assert(q[p]+q[p+1]>=2*(S*(k+1)/(2*k)));
     coeff15[j][k][p-2]=q[p];coeff15[j][k][p-1]=q[p+1];
   }
 }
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
 
 if(k<=12&&j<=8&&coeff15[j][k][0]){
   for(int t=0;t<8;t+=2)if(coeff15[j][k][t])ans=min(ans,v*coeff15[j][k][t]+w*coeff15[j][k][t+1]);return ans;}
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
I triple;I opt(int L,I lam){
 I A=x[L],Ahi=z[L];
 I fac=8*H*H;
 assert(lam>= (5*S+fac-1)/fac);
 D[0]=2*(S*A-(S*Ahi+fac-1)/fac-lam*S*N);
 da[0]=-2*N;
 // An originally multi-strip path can collapse to one positive
 // edge on rounding. It then has at least one zero-width edge.
 I nullcost=2*S*(lam-(5*S+fac-1)/fac);
 for(int i=1;i<=L;i++){
  I best=INF,der=0;if(i==L)triple=INF;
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
   if(i==L)triple=min(triple,cost+(!p?nullcost:0));if(cost<best){best=cost;der=da[p]+sz+((!p&&i==L)?2:0);}
  }
  D[i]=best;da[i]=der;
 }

 return D[L]/(2*S);
}
constexpr int RHO[]={0,5,10,12,14,16,18,20,22,24,26,28,30,35,40,50,60,80,100};
constexpr int R=sizeof(RHO)/sizeof(int);
constexpr int JMIN=3,JMAX=10;
// Expected output. Used to choose supports and checked after each size.
const I fixedF[100]={0,100000000,75000000,66666666,62500000,60000000,58333333,57142857,56250000,55555555,55000000,54545454,54166666,53846153,53571428,53010184,52681928,52383820,52139446,51906163,51659617,51421688,51194777,50997339,50816758,50659373,50508563,50362781,50217030,50077378,50015872};
const I threshF[100]={0,100000000,75000000,66666666,62500000,60000000,58333333,57142857,56250000,55555555,55000000,54545454,54166666,53846153,53571428,53333333,52878669,52573030,52257830,51935626,51708559,51499049,51287063,51072055,50856612,50666325,50511314,50367350,50235719};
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
   if(u<r || v<threshF[k])continue;
   I sc=u*t+100*v;
   if(sc>score){alpha=u;beta=v;score=sc;}
 }
 assert(alpha>=r && beta>=threshF[k]);
 for(int p=0;p<R;p++)MM[k][j][p]=min(MM[k][j][p],alpha*RHO[p]+100*beta);
}

void SMadd(int k,int j,I B,I lo,I hi,I zl,I zh){
 if(zl>70000000)return;zh=min(zh,70000000LL); I alpha=-1,beta=-1,score=-1;
 int t=k>=19&&k<=22?19:proxy(k,j);
 for(int a=-25;a<=25;a++){
   I c=a*1000000;
   if(c*S>r*(S-zh))break;
   I u=S_alpha(j,c,zl,zh),v=min(S,B+shift(a,lo,hi));
   if(u<r || v<threshF[k])continue;
   I sc=u*t+100*v;
   if(sc>score){alpha=u;beta=v;score=sc;}
 }
 assert(alpha>=r && beta>=threshF[k]);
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
 I addon=best;
 if(k>=13&&k<=28 && best<=F[k-2]+2000000){assert(opt(t,lam)==best);addon=triple/(2*S);}
 for(int j=JMIN;j<=JMAX;j++)MMadd(k,j,addon,lo,hi);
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
   if(n<12&&x[t]-((2+5*N)*S+8*H*H-1)/(8*H*H)>=target){
     I lb=x[t]-((2+5*N)*S+8*H*H-1)/(8*H*H);
     for(int h=0;h<=hiAlpha;h++)if(negM[n][h]+nf[h]>lb){
       assert(t>0 && opt(t,(5*S+8*H*H-1)/(8*H*H))>=negM[n][h]+nf[h]);
     }
     continue;
   }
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
I joint(int j,int k){
 const I A=128,Q=A*A*A;
 I ans=INF;
 for(int J=1;J<=j-2;J++){
   for(I X=0;X<=A;X++)for(I Z=0;Z<=A;Z++){
     I yz=X*Z;
     I v2=(Z*A-yz)*(A-X),w2=(A*A-yz)*(A-X);
     I v1=(X*A-yz)*(A-Z),w1=(A*A-yz)*(A-Z);
     auto old=[&](I v,I w,int n,int m){return pick[n][m]>=0?paircost(v,w,n,m):F[n]*v+F[m]*w;};
     auto calc=[&](int n){
        I c=INF;
        for(int l=1;l+J<=n-1;l++)c=min(c,old(v2,w2,l,n-1-J)+old(v1,w1,J,n-1-l));
        return c;
     };
     ans=min(ans,4*yz*A*S+calc(j)+calc(k));
   }
 }
 return ans/(2*Q)-(S+A*A-1)/(A*A);
}
void case2(int j,int k){
 const I A=140,Q=A*A*A;
 I rp[51];
 I g=min(joint(j,k),2*S-(S*S+F[j-2]+F[k-2]-1)/(F[j-2]+F[k-2]));
 for(int q=0;q<=50;q++)rp[q]=min(F[k-2],g-F[j]-q*100000);
 for(int J=1;J<=j-2;J++)for(int l=1;l+J<=k-1;l++){
   for(I X=0;X<=A;X++)for(I Z=0;Z<=A;Z++){
     I yz=X*Z;
     I v2=(Z*A-yz)*(A-X),w2=(A*A-yz)*(A-X);
     I v1=(X*A-yz)*(A-Z),w1=(A*A-yz)*(A-Z);
     auto old=[&](I v,I w,int n,int m){return pick[n][m]>=0?paircost(v,w,n,m):F[n]*v+F[m]*w;};
     I q2=old(v2,w2,l,k-1-J), q1=old(v1,w1,J,k-1-l);
     I v0=q1+q2+4*yz*A*S+2*X*(A-Z)*(A-Z)*F[j-2]-2*X*A*A*F[j];
     if(v0>=2*Q*rp[0]+2*X*A*A*5000000)continue;
     for(I q=0;q<=50;q++)rp[q]=min(rp[q],(v0-2*X*A*A*q*100000)/(2*Q));
   }
 }
 int want=proxy(k,j),opt=0;
 for(int i=1;i<=50;i++)if(rp[i]+i*want*1000>rp[opt]+opt*want*1000)opt=i;
 I a=F[j]+opt*100000,b=rp[opt]-(S+A*A-1)/(A*A);
 assert(a<=2*S-2*F[k-2]); printf("case %d %d G%.6f vs%.6f %.6f %.6f %.7f\n",k,j,g*1./S,(P[j][0]+P[k][0])*1./S,a*1./S,b*1./S,(a*.193+b)/S);fflush(stdout);
 if(b<threshF[k]){a=F[j];b=threshF[k];}
 for(int p=0;p<R;p++)MM[k][j][p]=min(MM[k][j][p],a*RHO[p]+100*b);
}
void run(){
 H=82;
 int L=0;
 z[0]=x[0]=S;
 while(z[L]*20000>S){
  x[L+1]=x[L]*H/(H+1);
  z[L+1]=(z[L]*H+H)/(H+1);
  ++L;assert(L<M);
 }

 // The single-strip induction is exact up to 12.
 load15();F[1]=S;
 puts("n   fraction   single   multiple   selected percentage by smaller count");
 for(auto& row:pick)for(auto& r:row)r=-1;
 for(int n=2;n<=28;n++){
  if(n==2)for(int a=0;a<=LMAX;a++)neg[n][a]=single(n,-dval(a));
  else {if(n>=12)start(n);solve(n,L);}
  I raw=n==2?3*S/4:min(P[n][0],single(n,0));
  if(n<=12){
    if(n>=3)assert(P[n][0]>=(S*(n+1)+2*n-1)/(2*n));
    F[n]=S*(n+1)/(2*n);
  }else F[n]=max(raw,fixedF[n]);
  // These three rows use the independent sharp theorems.
  if(n>=13&&n<=15)F[n]=S*(n+1)/(2*n);
  assert(F[n]<=F[n-1] && F[n]>=S/2);
  assert(F[n]==threshF[n]);if(n>=13 && n<=28)for(int i=JMIN;i<=JMAX;i++)case2(i,n); printf("%d %lld %lld %lld ",n,F[n],single(n,0),P[n][0]);
  if(n>=3&&n<=28) for(int j=2;j<=min(MAXJ,n);j++){
    // Select a valid linear bound before seeing the geometry.
    // The proxy ratio influences strength only.
    I best=0, ratio=63000000LL*j/n;
    for(int a=0;a<=LMAX;a++){
      if(P[n][a]<F[n] || P[n][a]>S || neg[j][a]>S || neg[j][a]<43750000 || thresh(a)<43750000)continue;
      I sc=min(neg[j][a]*ratio+P[n][a]*S,thresh(a)*ratio+F[n]*S);
      if(sc>best){best=sc;pick[j][n]=a;}
    }
    if(pick[j][n]>=0){
      int w=pick[j][n];
      assert(neg[j][w]+P[n][w]>=2*F[n]);
      assert(thresh(w)>=F[n]);
    }
    if(j>2) putchar(44);
    printf("%d",pick[j][n]);
  }
  puts("");fflush(stdout);
  
 }
}
} // namespace inner

namespace outer { int jjp,kkp;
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
constexpr I TA=35;
I coeff[100][20][R][2];
I singlequad(I x,I b,I e){ // x=100*ratio
   assert(e>S/2 && b>=S/2);
   I T=x*b+100*e,h=(100-x)*(S-b),a=T-h,g=max(0LL,2*T-S*(100+x)-h);
   assert(a>0);
   return T-(I)((Wide(g)*g+4*a-1)/(4*a));
}
I single2(int j,int k,I x){ if(j==3)return singlequad(x,F[j-1],F[k-1]);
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
     y[p]=min({MM[k][j][p],SM[k][j][p],single2(j,k,x),x*(j==3?76500000LL:70000000LL)+100*F[k]});
   }
   for(int p=1;p<R;p++){
     I b=(y[p]-y[p-1])/(RHO[p]-RHO[p-1]);
     I e=(y[p-1]-b*RHO[p-1])/100;
     coeff[k][j][p][0]=b;coeff[k][j][p][1]=e;if(e<F[k])printf("small %d %d %d %lld\n",k,j,p,F[k]-e);
     assert(b>=7*S/16 && e>=inner::threshF[k] && b<=(j==3?80:70)*S/100 && e<=7*S/10);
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
 if(j==3&&k==12)return inner::paircost(v,w,j,k); if(k>=12 && k<=28 && j>=JMIN && j<=JMAX) return nesting(v,w,j,k);if(k<=12&&j<=8&&inner::coeff15[j][k][0])return inner::paircost(v,w,j,k);

 return min(ans,min(v*neg[j][a0]+w*P[k][a0],v*thresh(a0)+w*F[k]));
}

// Crossing boxes in the middle interval at size 32.
constexpr I d=7900000,U=81000000,ell=7*(S-U)/16;
I discount[100],gain[100];
void init(){
 for(int j=4;j<=14;j++){
   I c=F[j-1];
   gain[j]=S/(2*j*(j-1));
   discount[j]=(d+j-1)/j+(d*d+4*c-1)/(4*c);
   assert(F[j]-discount[j]>=S/2);
   assert(P[j][0]>=S/2 && P[j][0]<=S);
 }
}
bool useCrossing;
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
   if(cost<best){best=cost;a=j+k;jjp=j;kkp=k;}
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
I dyn[M][100], ec[110],lam0;

struct Cand {int j,k,loss,kind; I val;};
Cand all[5000];int amount;bool save=false;
inline void add(int j,int k,int loss,I v,int kind){
 if(save){assert(amount<5000);all[amount++]={j,k,loss,kind,v};}
 int n=j+k+loss;
 v+=(j+k)*lam0*S; if(n<=2*N && v<ec[n]){ec[n]=v;}
}
struct Form{I a,b,c;};
Form mix[15][15][84];int lens[15][15];
void mixed(){
 for(int j=4;j<=14;j++)for(int k=4;k<=14;k++){
  I C=F[k-1];
  for(int a=0;a<80;a++){
   I U=a*S/80,H=(79-a)*7*S/1280;
   I best=-INF;Form f={};
   for(I h=0;h<=H&&h<=S-C-1;h+=250000)
    for(int b=0;b<=13&&b*1000000<=h;b++){
     I c=b*1000000;
     I alpha=(c||h)?P[j][b]:max(F[j],P[j][0]);
     if(alpha<F[j]-discount[j]||alpha>S)continue;
     for(I d0=-min(h-c,2*C/k);d0<=d+500000;d0+=500000){
       I g=min(d,d0);
       I beta=F[k]-(g+k-1)/k-(g*g+4*C-1)/(4*C);
       I gamma=(g+h-c)*U/S-(h+k-1)/k-(max(0LL,h*h+2*g*h)+4*C-1)/(4*C);
       if(beta<F[k]-discount[k]||beta>S||gamma< -2*d||gamma>2*d||4*max(0LL,gamma)>2*S-alpha-beta||alpha+beta+2*gamma<0)continue;
       I val=alpha*j*100+beta*k*100+gamma*k*28;
       if(val>best){best=val;f={alpha,beta,gamma};}
     }
    }
   assert(best>0);
   mix[j][k][lens[j][k]++]=f;
  }
  int n=lens[j][k];
  for(int a=n-1;a>=0;a--){
   auto t=mix[j][k][a];
   for(int b=0;b<n;b++)if(a!=b){
    auto q=mix[j][k][b];
    if(q.a<=t.a&&q.b<=t.b&&q.a+q.b+q.c<=t.a+t.b+t.c){
     mix[j][k][a]=mix[j][k][--n];break;
    }
   }
  }
  lens[j][k]=n;
 }
}
inline I evaluate(int j,int k,I v,I w,I ol,I oh){
 I z=INF;
 for(int a=0;a<lens[j][k];a++){
  auto f=mix[j][k][a];
  z=min(z,f.a*v+f.b*w+f.c*(f.c>=0?ol:oh));
 }
 return z;
}

void makeedge(I v,I w,I ol,I oh,int end){
 // For right endpoint flip the two orientations before this call.
 for(int c=0;c<=2*N;c++)ec[c]=INF;
 I ca=min(0LL,(3*v-7*oh-3)/4),cb=min(0LL,(3*w-7*oh-3)/4);
 for(int j=1;j<N;j++)for(int k=1;k<N;k++){
  I raw=v*F[j]+w*F[k];
  if(end){
    if(j<=k){
     I z=pick[j][k]<0?raw:paircost(v,w,j,k);
     add(j,k,0,z,1);
    }
    if(j>=4&&j<=10&&k>=11&&k<=28&&useCrossing){
      I gain=(k==11?(j<=8?inner::paircost(v,w,j,k):raw):nesting(v,w,j,k))-raw;
      add(j,k,2,raw+(gain*(k==11?14:TA)-99)/100,2);add(j,k,3,raw,3);
    }else add(j,k,2,raw,4);
  }
  bool a=useCrossing&&j>=4&&j<=14,b=useCrossing&&k>=4&&k<=14;
  if(!end)add(j,k,a&&b?2:0,raw,5);
  if(a)add(j,k,5,raw-v*discount[j],6);
  if(b)add(j,k,end?7:5,raw-w*discount[k],7);
  if(!a||!b)continue;
  add(j,k,end?10:8,raw-v*discount[j]-w*discount[k],8);
  int r=end?2:0;
  I pj=max(P[j][0],F[j]),pk=max(P[k][0],F[k]);
  add(j,k,r,v*pj+w*pk,10);
  add(j,k,r,v*F[j-1]+w*F[k-1]+min(ca,cb)*(gain[j]+gain[k]+2),11);
  auto sep=[&](int n,int m,I t){
    if(n==7&&m==5){constexpr I D=3200000;I c=F[n-1];return D*ol-t*((D+n-1)/n+(D*D+4*c-1)/(4*c));}
    return d*ol-t*discount[n];
  };
  add(j,k,r,raw+sep(j,k,v)+sep(k,j,w),12);
  add(j,k,r,evaluate(j,k,v,w,ol,oh),13);
  add(j,k,r,evaluate(k,j,w,v,ol,oh),14);
 }
}

int finalL; I lim;I prefix[M][100];
I pathV[100][6];long calls=0;
void search(int i,int a,int b,int free,I spent,int depth){
 ++calls;
 if(spent+prefix[i][free]>=lim)return;
 if(!i){
   if(useCrossing && depth>=3 && !a && !b){
     for(int side=0;side<2;side++){
       auto A=pathV[side?0:depth-1],B=pathV[side?1:depth-2];
       I j=A[2+side],k=A[3-side],jj=B[2+side],kk=B[3-side];
       if(j==1 && min(k,kk)==1 && jj>=4 && jj<=10 && max(k,kk)>=11 && max(k,kk)<=28)return;
     }
   }
   lim=spent+dyn[0][0];printf("found %d %.9f",finalL,lim/(2.*S*S));
   for(int d=0;d<depth;d++)printf(" [%lld t%lld %lld,%lld -%lld]",pathV[d][0],pathV[d][1],pathV[d][2],pathV[d][3],pathV[d][4]);
   puts("");fflush(stdout);return;
 }
 if(!a||!b||free<2)return;
 I Z=z[finalL],fac=8*H*H;
 for(int p=0;p<i;p++){
  if(!p&&i==finalL)continue;
  I t=S-z[i-p],v=max(0LL,x[finalL-i]-Z)*t/S,w=max(0LL,x[p]-Z)*t/S;
  I correction=((z[finalL-i]+z[p])*S+8*Z*z[i-p]+fac-1)/fac;
  I ol=max(0LL,x[finalL-i]-z[finalL-p])*max(0LL,x[p]-z[i])/S;
  I oh=((z[finalL-i]-x[finalL-p])*(z[p]-x[i])+S-1)/S;
  ol=max(0LL,min(min(v,w),ol));
  amount=0;save=true;
  if(i==finalL)makeedge(w,v,ol,oh,1);else makeedge(v,w,ol,oh,!p);
  save=false;
  const int n=amount;
  for(int r=0;r<n;r++){
    Cand u=all[r];int j=u.j,k=u.k;
    if(i==finalL)swap(j,k);
    int f=free-j-k-u.loss;
    if(j>a||k>b||f<0)continue;
    I val=spent+u.val+(j+k)*lam0*S-correction;
    if(val+prefix[p][f]>=lim)continue;
    pathV[depth][0]=i;pathV[depth][1]=u.kind;pathV[depth][2]=j;pathV[depth][3]=k;pathV[depth][4]=u.loss;
    // Only need to save the remaining candidates across recursion.
    Cand local[5000];if(p)copy(all+r+1,all+n,local+r+1);
    search(p,a-j,b-k,f,val,depth+1);
    if(p)copy(local+r+1,local+n,all+r+1);
  }
 }
}
static I cache[480][901][63];
I exact(int L){assert(L<=900);
 I A=x[L],Z=z[L],fac=8*H*H;lam0=(5*S+fac-1)/fac;
 for(int c=0;c<=2*N;c++)dyn[0][c]=INF;
 dyn[0][0]=2*(S*A-(S*Z+fac-1)/fac);
 for(int i=1;i<=L;i++){
  for(int c=0;c<=2*N;c++)dyn[i][c]=INF;
  for(int p=0;p<i;p++){
    if(i==L&&!p)continue;
    I b=S-z[i-p],v=max(0LL,x[L-i]-Z)*b/S,w=max(0LL,x[p]-Z)*b/S;
    I correction=((z[L-i]+z[p])*S+8*Z*z[i-p]+fac-1)/fac;
    I ol=max(0LL,x[L-i]-z[L-p])*max(0LL,x[p]-z[i])/S;
    I oh=((z[L-i]-x[L-p])*(z[p]-x[i])+S-1)/S;
    ol=max(0LL,min(min(v,w),ol));
    if(i==L)makeedge(w,v,ol,oh,1);
    else if(p && i+p>L){copy(cache[L-i][L-p],cache[L-i][L-p]+63,ec);}
    else {makeedge(v,w,ol,oh,!p);if(p && i+p<L)copy(ec,ec+63,cache[p][i]);}
    I *a=dyn[i],*b0=dyn[p];
    for(int e=2;e<=2*N-(p?2:0);e++){
      if(ec[e]>=INF)continue;
      I u=ec[e]-correction;
      for(int k=p?2:0;k<=(p?2*N-e:0);k++)
       if(u+b0[k]<a[k+e]){
        a[k+e]=u+b0[k];       }
    }
  }
 }
 int c=min_element(dyn[L],dyn[L]+2*N+1)-dyn[L];
 I val=dyn[L][c]-2*N*lam0*S;
 if(val/(2*S)<50000100){
  for(int i=0;i<=L;i++){prefix[i][0]=dyn[i][0];for(int c=1;c<=2*N;c++)prefix[i][c]=min(prefix[i][c-1],dyn[i][c]);}
  finalL=L;lim=2*S*50000100;calls=0;
  search(L,N,N,2*N,-2*N*lam0*S,0);
  printf("L %d %.9f calls %ld\n",L,lim/(2.*S*S),calls);fflush(stdout);
  val=lim;
 }
 return val/(2*S);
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
  for(int d=0;d<=L;d++){
    int t=d<=477?477-d:d;
    if(t>477&&t<870)continue;
    useCrossing=false;
    if(x[t]-((2+5*N)*S+8*H*H-1)/(8*H*H)>=50000200)continue;
    assert(t>0);
    I lo=(5*S+8*H*H-1)/(8*H*H),hi=S/80;
    I best=-INF,guess=max(lo,curr?curr:70000);
    for(int rep=0;rep<25&&lo<=hi;rep++){
     I ans=opt(t,guess);
     if(ans>best){best=ans;curr=guess;}
     if(best>=50000200)break;
     if(da[t]>0)lo=guess+1;else hi=guess-1;
     guess=(lo+hi)/2;
    }
    assert(best>0);
    printf("plain %d %lld %lld\n",t,best,curr);fflush(stdout);
    target=min(best,target);
  }
  printf("Plain minimum and tiny areas %lld\n",target);
  useCrossing=true;
  // Include the two transition indices in BOTH checks.
  for(int t=477;t<=870;t++){
    assert(z[t-1]<=21000000);
    I best=exact(t);
    printf("active %d %lld\n",t,best);fflush(stdout);
    target=min(target,best);
  }
  I child=F[n-1],g=max(0LL,2*child-S);
  I one=child-(g*g+4*child-1)/(4*child);
  F[n]=min(one,target);
  printf("Size %d, single %lld, multiple %lld, guarantee %lld\n",n,one,target,F[n]);
  
}
void run(){
 build();
 H=300;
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
// Check equal-area end costs for the separate one-edge argument.
 for(int j=1;j<=30;j++)for(int k=j;k<=30;k++)if(pick[j][k]>=0)
    assert(paircost(S,S,j,k)>=2*S*F[30]);
 for(int j=4;j<=10;j++)for(int k=12;k<=28;k++)
    assert(nesting(S,S,j,k)>=2*S*F[30]);
 mixed();F[31]=50003974;solve(32,L);
}
} // namespace outer
int main(){
 inner::run();
 outer::run();
 assert(inner::F[32]>=50000100);
}
