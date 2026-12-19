// Two-direction lower bounds for lower-left anchored rectangles.
// clang++ -O3 -std=c++17 SharpTwelve.cpp -o sharp && ./sharp
// See SharpTwelve.md for the proof and normalization.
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
I G[100];
int required;
I opt(int L,I lam){
 const I A=x[L],Ahi=z[L],fac=8*H*H;
 assert(lam>=(5*S+fac-1)/fac);
 const I nullcost=2*S*(lam-(5*S+fac-1)/fac);
 // d[i][r] requires at least r edges. State r=1 means one or more.
 static I d[M][4], slope[M][4];
 for(int r=0;r<=required;r++){
    d[0][r]=2*(S*A-(S*Ahi+fac-1)/fac-lam*S*N)+r*nullcost;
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
I bound(int n,int minedges){
 required=minedges;


 H=120;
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
   I err=((1+5*N)*S+8*H*H-1)/(8*H*H);
   assert(S-err>=ans); // rounded endpoint zero
   if(x[t]-err>=ans)continue;
   // Any one lambda certifies its own bound. Starting near the
   // preceding witness and trying other values affects only strength.
   I lo=(5*S+8*H*H-1)/(8*H*H),hi=S/4;
   I best=-S,guess=max(lo,curr==0?S/(n*n):curr);
   for(int rep=0;rep<32&&lo<=hi;rep++){
    I v=opt(t,guess);
    if(v>best){best=v;curr=guess;}
    if(best>=ans||da[t]==0)break;
    if(da[t]>0)lo=guess+1;else hi=guess-1;
    guess=(lo+hi)/2;
   }
   ans=min(ans,best);
  }
  return ans;
}

// Scale polynomial coefficients by 5040, multiples of each 2(j-1).
using Wide=__int128;
I paircost(I v,I w,int j,int k){
 assert(v>=0&&v<=w&&j<=k);
 if(j==1 || !w) return v*F[j]+w*F[k];
 const I U=5040;
 I c=U*j/(2*(j-1)), d=U*k/(2*(k-1));
 I p=(w-v)*(U-c);
 I a=v*c+w*d-p, b=U*(v+w)-2*(v*c+w*d)+p;
 assert(a>0);
 Wide denom=4*a;
 Wide numer=denom*(v*c+w*d)-Wide(min(0LL,b))*min(0LL,b);
 I ans=(I)(numer*S/(denom*U));
 if(k>=3) ans=min(ans,v*F[j]+w*G[k]);
 return ans;
}
I pairbound(int n){
 const I R=100, Q=R*R*R;
 I ans=S;
 for(int j=1;j<n-1;j++)for(int l=1;j+l<=n-1;l++)
 for(I X=0;X<=R;X++)for(I Y=0;Y<=R;Y++){
   I subtotal=2*X*Y*R*S;
   subtotal+=paircost(X*(R-Y)*(R-Y),(R*R-X*Y)*(R-Y),j,n-1-l);
   subtotal+=paircost(Y*(R-X)*(R-X),(R*R-X*Y)*(R-X),l,n-1-j);
   ans=min(ans,subtotal/(2*Q));
 }
 return ans-(S+2*R*R-1)/(2*R*R);
}
int main(){
 F[1]=S; F[2]=3*S/4;
 I previous=S;
 puts("n  basic_multi  min3  paired  certified_multi  sharp_floor");
 for(int n=3;n<=12;n++){
   I single_merge=F[n-1];
   I basic=min(single_merge,bound(n,2));
   I min3=0,paired=0;
   G[n]=basic;
   if(n>=4){
     min3=min(previous,bound(n,3));
     paired=min(single_merge,pairbound(n));
     G[n]=max(basic,min(min3,paired));
   }
   previous=basic;
   assert(G[n]>=(S*(n+1)+2*n-1)/(2*n));
   F[n]=S*(n+1)/(2*n);
   printf("%d %lld %lld %lld %lld %lld\n",n,basic,min3,paired,G[n],F[n]);
   fflush(stdout);
 }
}
