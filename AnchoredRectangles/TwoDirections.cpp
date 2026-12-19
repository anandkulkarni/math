// Two-direction lower bounds for lower-left anchored rectangles.
// clang++ -O3 -std=c++17 TwoDirections.cpp -o two && ./two
// See TwoDirections.md for the proof and normalization.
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
   I cost=D[p]+F[idx[j]]*v+F[idx[k]]*h + lam*S*(idx[j]+idx[k])-(correction+fac-1)/fac;
   if(!p&&i==L)cost+=nullcost;
   if(cost<best){best=cost;der=da[p]+idx[j]+idx[k]+((!p&&i==L)?2:0);}
  }
  D[i]=best;da[i]=der;
 }

 return D[L]/(2*S);
}
int main(){
 puts("n   guaranteed fraction in units of 1e-8");
 puts("1 100000000\n2 75000000");
 H=120;
 int L=0;
 z[0]=x[0]=S;
 while(z[L]*300>S){
  x[L+1]=x[L]*H/(H+1);
  z[L+1]=(z[L]*H+H)/(H+1);
  ++L;assert(L<M);
 }
 F[1]=S;F[2]=3*S/4;
 for(int n=3;n<=28;n++){
  N=n-1;
  I ans=S-(S*S+4*F[N]-1)/(4*F[N]);
  // For n <= 9 the one-strip step is exact by separate induction.
  I sharp_ceiling=((n+1)*S+2*n-1)/(2*n);
  if(n<=9) ans=sharp_ceiling;
  for(int m=2;m<=N;m++)ans=min(ans,F[n-m]-((m+1)*F[n-m]-S+299)/300);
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
  if(n<=9){
   assert(ans==sharp_ceiling);
   ans=(n+1)*S/(2*n);
  }
  assert(ans>0 && ans<=F[n-1]);
  F[n]=ans;
  printf("%d %lld\n",n,ans);fflush(stdout);
  if(ans<S/2)break;
 }
}
