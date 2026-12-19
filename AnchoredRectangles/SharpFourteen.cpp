// Two-direction lower bounds for lower-left anchored rectangles.
// clang++ -O3 -std=c++17 SharpFourteen.cpp -o sharp && ./sharp
// See SharpFourteen.md for the proof and normalization.
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <cstdlib>
using namespace std;
using I=long long;
constexpr I S=100000000, INF=1LL<<60;
constexpr int M=5000;
I x[M],z[M],F[100],da[M];int idx[100],len,N;
I H;

// Evaluate one choice of multiplier. All arithmetic is in integers.
// d[i][r] stores twice the adjusted area times S^2. da[i] tracks the
// selected path slope, used only to choose the next trial multiplier.
I G[100],C;
int required;
I opt(int L,I lam){
 const I A=x[L],Ahi=z[L],fac=8*H*H;
 assert(lam>=(5*S+fac-1)/fac);
 const I nullcost=2*S*(lam-(5*S+fac-1)/fac);
 // d[i][r] requires at least r edges. State r=1 means one or more.
 static I d[M][5], slope[M][5];
 for(int r=0;r<=required;r++){
    d[0][r]=2*((S+C)*A-((S+C)*Ahi+fac-1)/fac-lam*S*N)+r*nullcost;
    slope[0][r]=-2*N+2*r;
 }
 for(int i=1;i<=L;i++){
  for(int r=1;r<=required;r++) d[i][r]=INF;
  int j=0,k=0;
  I right=max(0LL,x[L-i]-Ahi);
  for(int p=i-1;p>=0;p--){
   I b=S-z[i-p],rh=max(0LL,x[p]-Ahi);
   I v=right*b/S, h=rh*b/S;
   while(j+1<len && (F[idx[j]]-F[idx[j+1]])*v>lam*S*(idx[j+1]-idx[j]))j++;
   while(k+1<len && (F[idx[k]]-F[idx[k+1]])*h>lam*S*(idx[k+1]-idx[k]))k++;
   I correction=(z[L-i]+z[p])*S+8*Ahi*z[i-p];
   I edge=F[idx[j]]*v+F[idx[k]]*h + lam*S*(idx[j]+idx[k])-(correction+fac-1)/fac;
   for(int r=1;r<=required;r++){
     int prev=p?max(1,r-1):r-1;
     if(d[p][prev]+edge<d[i][r]){
       d[i][r]=d[p][prev]+edge;
       slope[i][r]=slope[p][prev]+idx[j]+idx[k];
     }
   }
  }
 }
 da[L]=slope[L][required];
 return d[L][required]/(2*S);
}
I three(int,I);
I bound(int n,int minedges,bool exactly=false){
 required=minedges;


 H=72;
 int L=0;
 z[0]=x[0]=S;
 while(z[L]*300>S){
  x[L+1]=x[L]*H/(H+1);
  z[L+1]=(z[L]*H+H)/(H+1);
  ++L;assert(L<M);
 }
 F[1]=S;F[2]=3*S/4;

  N=n-1;
  I ans=90000000;
  for(int m=required;m<=N;m++)ans=min(ans,F[n-m]-((m+1)*F[n-m]-S+299)/300);
  // Build the lower convex hull over allowable counts.
  len=0;
  for(int j=1;j<=n-required;j++){
   while(len>=2){
    int a=idx[len-2],b=idx[len-1];
    if((F[a]-F[b])*(j-b)>(F[b]-F[j])*(b-a))break;
    len--;
   }
   idx[len++]=j;
  }
  I curr=0;
  // Visit 2H,...,L and then 2H-1,...,1.
  assert(L>=2*H);
  for(int d=0;d<L;d++){
   int t=(2*H+d<=L?2*H+d:L-d);
   I err=((2+5*N)*S+8*H*H-1)/(8*H*H);
   assert(S-err>=ans); // rounded endpoint zero
   if(x[t]-err>=ans)continue;
   // Any one lambda certifies its own bound. Starting near the
   // preceding witness and trying other values affects only strength.
   I lo=(5*S+8*H*H-1)/(8*H*H),hi=S/4;
   I best=-S,guess=max(lo,curr==0?S/(n*n):curr);
   for(int rep=0;rep<32&&lo<=hi;rep++){
    I v=exactly?three(t,guess):opt(t,guess);
    if(v>best){best=v;curr=guess;}
    if(best>=ans||da[t]==0)break;
    if(da[t]>0)lo=guess+1;else hi=guess-1;
    guess=(lo+hi)/2;
   }
   ans=min(ans,best);
  }
  return ans;
}

// Scale polynomial coefficients by 55440, multiples of each 2(j-1).
using Wide=__int128;
I K[20][20],L0[20][20],profile[20],cc[20]={0,0,0,0,0,0,0,8000000,6000000,4000000,3000000,2000000};
// A merging end needs a slight discount in its smaller direction only.
I weak(int j){return F[j]-(j==3?400000:0);}
bool useProfile=false;
I cost(I v,I w,int j,int k){
 assert(v>=0 && v<=w && j<=k);
 if(!w || j==1) return v*F[j]+w*F[k];
 // Common-height z and nested widths give a quadratic for the single-record case.
 const I U=55440;
 I c=U*j/(2*(j-1)), d=U*k/(2*(k-1));
 I p=(w-v)*(U-c);
 I a=v*c+w*d-p, b=U*(v+w)-2*(v*c+w*d)+p;
 assert(a>0 && U%(2*(j-1))==0 && U%(2*(k-1))==0);
 Wide denom=4*a;
 Wide numer=denom*(v*c+w*d)-Wide(min(0LL,b))*min(0LL,b);
 I ans=(I)(numer*S/(denom*U));
 if(k>=3){
   if(useProfile && 3<=j && j<=6 && 7<=k && k<=11){
     ans=min(ans,v*G[j]+w*G[k]);
     ans=min(ans,v*K[j][k]+w*L0[j][k]);
     I t=cc[k]; I reduced=F[j]-(t+j-1)/j-(t*t*(j-1)+2*j*S-1)/(2*j*S);
     assert(K[j][k]>=F[12] && L0[j][k]>=F[k]);
     assert(reduced>=F[12] && profile[k]>=F[k]);
     assert(K[j][k]+L0[j][k]>=weak(j)+F[k]);
     assert(reduced+profile[k]>=weak(j)+F[k]);
     ans=min(ans,v*reduced+w*profile[k]);
   }else ans=min(ans,v*F[j]+w*G[k]);
 }
 return ans;
}
I pairbound(int n,bool unpaired=false){
 const I R=110, Q=R*R*R;
 I ans=S;
 for(int j=1;j<n-1;j++)for(int l=1;j+l<=n-1;l++)
 for(I X=0;X<=R;X++)for(I Y=0;Y<=R;Y++){
   I subtotal=2*X*Y*R*(S+C);
   I v=X*(R-Y)*(R-Y),w=(R*R-X*Y)*(R-Y);
   subtotal+=unpaired?v*weak(j)+w*F[n-1-l]:cost(v,w,j,n-1-l);
   subtotal+=cost(Y*(R-X)*(R-X),(R*R-X*Y)*(R-X),l,n-1-j);
   ans=min(ans,subtotal/(2*Q));
 }
 return ans-(S+2*R*R-1)/(2*R*R);
}

I three(int L,I lam){
 const I A=x[L],Ahi=z[L],fac=8*H*H;
 static I edge[M]; static int num[M];
 for(int i=0;i<=L;i++){
   I v=max(0LL,x[L-i]-Ahi)*(S-z[i])/S, w=(S-Ahi)*(S-z[i])/S;
   I correction=(z[L-i]+S)*S+8*Ahi*z[i];
   edge[i]=INF;
   for(int j=1;j<=N-2;j++)for(int k=j;k<=N-2;k++){
     I value=cost(v,w,j,k)+lam*S*(j+k);
     if(value<edge[i]){edge[i]=value;num[i]=j+k;}
   }
   edge[i]-=(correction+fac-1)/fac;
 }
 I best=INF;
 for(int i=0;i<=L;i++){
  int j=0,k=0;
  I right=max(0LL,x[L-i]-Ahi);
  for(int p=i;p>=0;p--){
   I b=S-z[i-p],rh=max(0LL,x[p]-Ahi);
   I v=right*b/S, h=rh*b/S;
   while(j+1<len && (F[idx[j]]-F[idx[j+1]])*v>lam*S*(idx[j+1]-idx[j]))j++;
   while(k+1<len && (F[idx[k]]-F[idx[k+1]])*h>lam*S*(idx[k+1]-idx[k]))k++;
   I correction=(z[L-i]+z[p])*S+8*Ahi*z[i-p];
   I value=edge[p]+edge[L-i]+F[idx[j]]*v+F[idx[k]]*h + lam*S*(idx[j]+idx[k])-(correction+fac-1)/fac;
   if(value<best){best=value;da[L]=num[p]+num[L-i]+idx[j]+idx[k]-2*N;}
  }
 }
 return (2*(S*A-(S*Ahi+fac-1)/fac-lam*S*N)+best)/(2*S);
}

// For a small single box, larger multi, enumerate a supporting linear form

void tighten(int j,int k){
 const I R=100;
 const I Q=R*R*R;
 const I step=S/1000;
 // slope values F[j] - d
 static I g[101],h[101];
 for(int i=0;i<=100;i++)g[i]=S;
 fill(h,h+101,INF);
 I base=F[k-2];

 for(int J=j-1;J<=k-2;J++)for(int l=1;l<=k-1-J;l++){
  for(I X=0;X<=R;X++) for(I Z=0;Z<=R;Z++){
   I A=X*Z;
   I v=(Z*R-A)*(R-X), w=(R*R-A)*(R-X);
   I shared=2*S*X*Z*R+cost(v,w,l,k-1-J);
   I xz=cost((X*R-A)*(R-Z),(R*R-A)*(R-Z),J,k-1-l)+shared;
   I costFull=xz+2*X*(S*Z*R+F[j-1]*(R-Z)*(R-Z));
   h[X]=min(h[X],costFull);
   base=min(base,(cost(X*R*(R-Z),R*R*(R-Z),J,k-1-l)+shared)/(2*Q));
   // r=z, w=z
   I costLow=xz+2*X*Z*R*S;
   for(I u=0;u<=100;u++){
    I slope=F[j]-u*step;
    g[u]=min(g[u],(costLow-2*X*Z*R*slope)/(2*Q));
   }
  }
 }
 I best=0;
 for(I u=0;u<=100;u++){
   I slope=F[j]-u*step;
   I v=min(g[u],base);
   I b=F[k-2],t=max(0LL,2*b-2*S+slope);v=min(v,b-(t*t+4*b-1)/(4*b)); b+=F[j-1]; t=max(0LL,2*b-2*S);v=min(v,b-slope-(t*t+4*b-1)/(4*b));
   for(I X=0;X<=R;X++) v=min(v,(h[X]-2*X*R*R*slope)/(2*Q));
   v-= (2*S+R*R-1)/(R*R);
   int p=j==3?25:j==4?29:j==5?33:36;
   if(v*100+slope*p>best){K[j][k]=slope;L0[j][k]=v;best=v*100+slope*p;}
 }
 printf("jk %d %d %lld %lld vs %lld %lld\n",j,k,K[j][k],L0[j][k],F[j],G[k]);
}

int main(){
 I G0[]={0,S,75000000,70366527,64768157,61794620,59593418,58318911,57138333,56246428,55459162,54854626,54294286};
 for(int i=1;i<=12;i++){G[i]=G0[i];F[i]=S*(i+1)/(2*i);}

 F[13]=53846153;G[13]=53862093;
 for(int k=7;k<=11;k++){
   C=cc[k];
   I f=F[k-3],t=max(0LL,2*f-S-C);
   I merge=min(f-(t*t+4*f-1)/(4*f),bound(k-1,2));
   profile[k]=min(merge,bound(k,3));
   printf("P %d %lld %lld\n",k,C,profile[k]);
 }
 C=0;
 for(int j=3;j<=6;j++)for(int k=7;k<=11;k++)tighten(j,k);
 useProfile=true;
 for(int j=1;j<13;j++) assert(weak(j)>=weak(j+1));
 I m2=pairbound(14), merge3=pairbound(13,true),m3=bound(14,3,true);
 // For a collapse of the ordinary m>=4 estimate, use the ordinary
 // m>=3 estimate for n=13 (or an n=12 ordinary fallback).
 useProfile=false;
 I m4=bound(14,4),merge4=min(bound(13,3),53764550LL);
 I result=min({m2,m3,m4,merge3,merge4,F[13]});
 printf("m2 %lld m3 %lld merge3 %lld m4 %lld merge4 %lld\n",m2,m3,merge3,m4,merge4);
 printf("certified multi %lld\n",result);
 assert(28*result>15*S);
}
