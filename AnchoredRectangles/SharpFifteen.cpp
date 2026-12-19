// Two-direction lower bounds for lower-left anchored rectangles.
// clang++ -O3 -std=c++17 SharpFifteen.cpp -o sharp && ./sharp
// See SharpFifteen.md for the proof and normalization.
#include <cstdio>
#include <algorithm>
#include <cassert>
using namespace std;
using I=long long;
constexpr I S=100000000, INF=1LL<<60;
constexpr int M=5000;
I x[M],z[M],F[100],da[M];
int idx[100],len,N;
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
constexpr int HA=48, HB=200, HF=50;
I opt2(int,I);
I three(int,I);
bool newP=false;
// n<15 builds the auxiliary profiles with the old pairing enabled only
// for exactly three strips, or runs the ordinary path test. For n=15,
// minedges=2 handles the tails, minedges=3 the central log interval.
I bound(int n,int minedges,bool exactly=false){
 required=minedges;
 H=n==15?(minedges==3?HB:HF):HA;
 int L=0;
 z[0]=x[0]=S;
 while(z[L]*2000>S){
  x[L+1]=x[L]*H/(H+1);
  z[L+1]=(z[L]*H+H)/(H+1);
  ++L;assert(L<M);
 }

  N=n-1;
  I ans=n==15?53350000:90000000;
  for(int m=required;m<=N;m++)ans=min(ans,F[n-m]-((m+1)*F[n-m]-S+1999)/2000);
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
   if(n==15){
      if(minedges==3 && (10*t<11*H || 5*t>16*H))continue;
      if(minedges==2 && (t>=60 && t<=150))continue;
    }
    I err=((2+5*N)*S+8*H*H-1)/(8*H*H);
   assert(S-err>=ans); // rounded endpoint zero
   if(x[t]-err>=ans)continue;
   // Any one lambda certifies its own bound. Starting near the
   // preceding witness and trying other values affects only strength.
   I lo=(5*S+8*H*H-1)/(8*H*H),hi=S/4;
   I best=-S,guess=max(lo,curr==0?S/(n*n):curr);
   for(int rep=0;rep<32&&lo<=hi;rep++){
    I v=(n==15&&minedges==3)?opt2(t,guess):exactly?three(t,guess):opt(t,guess);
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
// Only case1 uses the old SharpFourteen profile inside its test.
bool useProfile=false;
I old(I v,I w,int j,int k){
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
     assert(K[j][k]>=F[13] && L0[j][k]>=F[k]);
     assert(reduced>=F[13] && profile[k]>=F[k]);
     ans=min(ans,v*reduced+w*profile[k]);
   }else ans=min(ans,v*F[j]+w*G[k]);
 }
 return ans;
}

I Wa[16][16],Wb[16][16],Ta[16][16],Tb[16][16],Xa[16][16],Xb[16][16],Ya[16][16],Yb[16][16];
bool active[16][16];
// The two exact alternatives for a common unique record.
I common(I v,I w,int j,int k){
 assert(v>=0 && v<=w && j<=k);
 if(!w||j==1)return v*F[j]+w*F[k];
 const I U=55440;
 I c=U*j/(2*(j-1)),d=U*k/(2*(k-1));
 assert(U%(2*(j-1))==0 && U%(2*(k-1))==0);
 auto calc=[&](I p,I r){
  I a=v*c+w*d-p, b=U*(v+w)-2*(v*c+w*d)+r;
  assert(a>=0);
  if(!a){assert(b>=0);return (I)(Wide(v*c+w*d)*S/U);}
  Wide denom=4*a;
  Wide numer=denom*(v*c+w*d)-Wide(min(0LL,b))*min(0LL,b);
  return (I)(numer*S/(denom*U));
 };
 return min(calc((w-v)*d,(w-v)*d),calc(-(w-v)*c,(w-v)*(U-c)));
}
I cost(I v,I w,int j,int k){
 if(!newP||!active[j][k])return old(v,w,j,k);
 I a=common(v,w,j,k);
 a=min(a,Wa[j][k]*v+Wb[j][k]*w);
 if(j>=3)a=min(a,Ta[j][k]*v+Tb[j][k]*w);
 a=min(a,Xa[j][k]*v+Xb[j][k]*w);
 a=min(a,Ya[j][k]*v+Yb[j][k]*w);
 return a;
}
I pairbound(int n,bool unpaired=false){
 const I R=n==15?300:140, Q=R*R*R;
 I ans=S;
 for(int j=1;j<n-1;j++)for(int l=1;j+l<=n-1;l++)
 for(I X=0;X<=R;X++)for(I Y=0;Y<=R;Y++){
   I subtotal=2*X*Y*R*(S+C);
   I v=X*(R-Y)*(R-Y),w=(R*R-X*Y)*(R-Y);
   subtotal+=unpaired?v*F[j]+w*F[n-1-l]:cost(v,w,j,n-1-l);
   subtotal+=cost(Y*(R-X)*(R-X),(R*R-X*Y)*(R-X),l,n-1-j);
   ans=min(ans,subtotal/(2*Q));
 }
 return ans-(S+2*R*R-1)/(2*R*R);
}

// Exact three-strip profile test with a paired first and last edge.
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
 return (2*((S+C)*A-((S+C)*Ahi+fac-1)/fac-lam*S*N)+best)/(2*S);
}

constexpr int Qmax=40;
// Large box has two records, small box has one. Both modes are valid.
void case1(int j,int k,int want){
 const I R=100,Q=R*R*R;
 const int mdn=2;
 I rp[Qmax+1];
 for(int i=0;i<=Qmax;i++)rp[i]=S;

 for(int J=j-1;J<=k-2;J++)for(int l=1;l+J<=k-1;l++){
   I snap[mdn][Qmax+1];for(auto& row:snap)fill(row,row+Qmax+1,S);

   for(I X=0;X<=R;X++)for(I Z=0;Z<=R;Z++){
     I yz=X*Z;
     I v2=(Z*R-yz)*(R-X),w2=(R*R-yz)*(R-X);
     I q2=old(v2,w2,l,k-1-J);
     // modes normalized by 2*R^3*S
     auto test=[&](I x,I r,I X,I Z,I B,I q2){
       I A=max(x,B), v=(X*R-x)*(R-Z),w=(R*R-x)*(R-Z),u=(r-x)*(R-Z),sc=max(x*R,r*Z);
       I q1=old(v,w,J,k-1-l),cs=old(u,v,j-1,J),ch=old(u,w,j-1,k-1-l);
       I vals[]={q1+2*u*F[j-1]+q2,cs+ch+q2};
       I base=2*S*(A*R+sc);
       for(int md=0;md<mdn;md++){
         I val=base+vals[md];
         if(val-2*F[j]*r*R>=2*snap[md][Qmax]*Q)continue;
         I v0=val-2*F[j]*r*R;
         I step=2*(S/1000)*r*R;
         for(I q=0;q<=Qmax;q++){
           I t=v0+q*step;
           if(t<snap[md][q]*2*Q)snap[md][q]=t/(2*Q);
         }
       }
     };
     test(0,0,X,Z,yz,q2);
     test(0,X*R,X,Z,yz,q2);
     test(yz,yz,X,Z,yz,q2);
     test(yz,X*R,X,Z,yz,q2);
     if(!X){
       I h=Z,uu=(R-h)*(R-h)*R;
       test(h*R,h*R,R,h,h*R,0);
       test(h*R,R*R,R,h,h*R,0);
       test(h*R,h*R,h,h,h*R,old(0,uu,l,k-1-J));
       test(h*R,h*R,h,R,h*R,old(uu,uu,l,k-1-J));
     }
   }
   for(int i=0;i<=Qmax;i++){
     int im=0;for(int a=1;a<mdn;a++) if(snap[a][i]>snap[im][i])im=a;
     rp[i]=min(rp[i],snap[im][i]);
   }
 }

 int best=0;for(int i=1;i<=Qmax;i++)if(rp[i]-i*want*100>rp[best]-best*want*100)best=i;
 Wa[j][k]=F[j]-best*100000;
 Wb[j][k]=rp[best]-(S+R*R-1)/(R*R);
}
// Both boxes have two records. Only the dense grid vertex is nontrivial.
void case2(int j,int k,int want){
 if(j<3||k<5) return;
 const I R=100,Q=R*R*R;
 I rp[51];
 for(int q=0;q<=50;q++)rp[q]=min(F[k-2],G[j]+G[k]-F[j]-q*100000);
 for(int J=1;J<=j-2;J++)for(int l=1;l+J<=k-1;l++){
   for(I X=0;X<=R;X++)for(I Z=0;Z<=R;Z++){
     I yz=X*Z;
     I v2=(Z*R-yz)*(R-X),w2=(R*R-yz)*(R-X);
     I q2=old(v2,w2,l,k-1-J);
     I q1=old((X*R-yz)*(R-Z),(R*R-yz)*(R-Z),J,k-1-l);
     I v0=q1+q2+4*yz*R*S+2*X*(R-Z)*(R-Z)*F[j-2]-2*X*R*R*F[j];
     if(v0>=2*Q*rp[0]+2*X*R*R*5000000)continue;
     for(I q=0;q<=50;q++)rp[q]=min(rp[q],(v0-2*X*R*R*q*100000)/(2*Q));
   }
 }
 int opt=0;for(int i=1;i<=50;i++)if(rp[i]+i*want*100>rp[opt]+opt*want*100)opt=i;
 Ta[j][k]=F[j]+opt*100000; assert(Ta[j][k]<=2*S-2*(F[k-2]+1));
 Tb[j][k]=rp[opt]-(S+R*R-1)/(R*R);
}
// Interior crossing boxes and the one-survivor verification.
constexpr I d=6200000;
I discount[100],gain[100];
void init(){
 for(int j=4;j<=12;j++){
   I c=F[j-1];
   gain[j]=S/(2*j*(j-1));
   discount[j]=(d+j-1)/j+(d*d+4*c-1)/(4*c);
   assert(discount[j]<2000000 && G[j]>=F[j] && G[j]<=S);
   assert(F[j]-discount[j]+F[10]>=108000000);
   if(j<=10)assert(F[j]-discount[j]>=54000000);
 }
}

// The paired contributions are in doubled area units, scale S^2.
I cross(I v,I h,I ol,I oh,I lam,int &a,I nul,bool boundary){
 I cost[2][6], best=INF;
 int size[2][6]={};
 // 0 unrestricted, 1 outside 4..12, 2 multiple, 3 shared,
 // 4 separated, 5 separately discounted after losing a partner.
 for(int i=0;i<2;i++){
   I t=(i?h:v);
   fill(cost[i],cost[i]+6,INF);
   for(int j=1;j<=N-2;j++){
     auto upd=[&](int k,I val,int b=0){
       if(val<cost[i][k]){cost[i][k]=val;size[i][k]=j+b;}
     };
     I u=t*F[j]+lam*S*j;
     upd(0,u);
     if(j<4||j>12)upd(1,u);
     else{
       upd(2,u+t*(G[j]-F[j]));
       upd(3,u+gain[j]*max(0LL,t-oh));
       upd(4,u-t*discount[j]+d*ol);
       upd(5,u-t*discount[j]+2*nul,4);
     }
   }
 }
 auto put=[&](int i,int j,bool missingEnd){
   I val=cost[0][i]+cost[1][j]+(missingEnd?nul:0);
   if(val<best){best=val; a=size[0][i]+size[1][j]+(missingEnd?2:0);}
 };
 put(1,0,boundary); put(0,1,boundary);
 put(2,0,boundary); put(0,2,boundary);
 put(3,3,boundary); put(4,4,boundary);
 put(5,0,false); put(0,5,false); put(5,5,false);
 return best;
}

I tweak(I v,I w,I lam,int& a){
 assert(v<=w);
 I best=INF;
 for(int j=1;j<=N-2;j++)for(int k=j;k<=N-2;k++){
    I val=cost(v,w,j,k)+lam*S*(j+k);
    if(val<best){best=val;a=j+k;}
 }
 return best;
}
// Positive-edge count capped at three. Paths of length one and two
// after removing the zero edges are handled outside this test.
I D[M][4],sl[M][4];
I opt2(int L,I lam){
 I A=x[L],Ahi=z[L];
 I fac=8*H*H;
 assert(lam>= (5*S+fac-1)/fac);
 D[0][0]=2*(S*A-(S*Ahi+fac-1)/fac-lam*S*N);
 sl[0][0]=-2*N;
 assert(required==3 && N==14);
 I nullcost=2*S*(lam-(5*S+fac-1)/fac);
 for(int i=1;i<=L;i++){
  fill(D[i],D[i]+4,INF);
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
   for(int u=1;u<=N-2;u++){
       av=min(av,F[u]*v+lam*S*u);
       ah=min(ah,F[u]*h+lam*S*u);
   }
   assert(base==av+ah);
#endif

   I o=max(0LL,x[L-i]-z[L-p])*max(0LL,x[p]-z[i])/S;
   I oh=((z[L-i]-x[L-p])*(z[p]-x[i])+S-1)/S;
   o=max(0LL,min(min(v,h),o));
   bool end=(!p||i==L);
   I penalty=(correction+fac-1)/fac;
   auto push=[&](I cost,int n){
     for(int r=(p?1:0);r<=(p?required:0);r++){
       int f=min(required,r+1);
       I score=D[p][r]+cost-penalty;
       if(score<D[i][f]){
          D[i][f]=score;sl[i][f]=sl[p][r]+n;
       }
     }
   };
   // Merged ordinary pair. At an intact boundary use a nested pair.
   push(base+nullcost,sz+2);
   if(end){
     int a=0;
     I u=(!p?tweak(v,h,lam,a):tweak(h,v,lam,a));
     push(u,a);
   }
   int a=0;
   I u=cross(v,h,o,oh,lam,a,nullcost,end);
   push(u,a);
  }
 }
 da[L]=sl[L][3];
 return D[L][3]/(2*S);
}

// Two positive edges. Index by orientation and by lost-count class,
// then take prefix minima over the two surviving count budgets.
I reduce2(int Hgrid){
 constexpr int R=340,Q=R*R*R;
 I fac=8*Hgrid*Hgrid; constexpr int lim=12;
 I co[2][5][14][14];
 int lo[]={0,1,1,4,4},hi[]={0,1,4,1,4};
 I ans=S;
 for(I X=0;X<=R;X++)for(I Y=X;Y<=R;Y++){
   I A=X*Y*R;
   I zero=((Q+9*A)*S+2*fac-1)/(2*fac);
   I adj=((2*(A+Q)+(R*R+8*X*Y)*(X+Y))*S+fac-1)/fac;
   for(int side=0;side<2;side++){
     I a=side?Y:X,b=side?X:Y, v=a*(R-b)*(R-b),w=(R*R-X*Y)*(R-b);
     for(int i=0;i<5;i++){
       for(int j=0;j<=lim;j++)co[side][i][j][0]=co[side][i][0][j]=INF;
     }
     for(int j=1;j<=lim;j++)for(int k=1;k<=lim;k++){
       I extra=zero*(j+k), denom=v*F[j]+w*F[k]+extra;
       auto update=[&](int i,I val){
         co[side][i][j][k]=min(val,min(co[side][i][j-1][k],co[side][i][j][k-1]));
       };
       bool u=j>=4,w0=k>=4;
       update(0,j<=k?cost(v,w,j,k)+extra:INF);
       update(1,u&&w0?min(denom,denom+v*(2*d-discount[j])-w*discount[k]):denom);
       update(2,u?denom-v*discount[j]:INF);
       update(3,w0?denom-w*discount[k]:INF);
       update(4,u&&w0?denom-v*discount[j]-w*discount[k]:INF);
     }
   }
   for(int p=0;p<5;p++)for(int q=0;q<5;q++){
     int n0=14-max(1,lo[p]+hi[q]),n1=14-max(1,hi[p]+lo[q]);
     I best=INF;
     for(int j=1;j<n0;j++)for(int k=1;k<n1;k++)best=min(best,co[0][p][j][k]+co[1][q][n1-k][n0-j]);
     I f=(2*A*S+best-28*zero-adj)/(2*Q);
     ans=min(ans,f);
   }
 }
 return ans-(S+2*R*R-1)/(2*R*R);
}
int main(){
 I G0[]={0,S,75000000,70366527,64768157,61794620,59593418,58318911,57138333,56246428,55459162,54854626,54294286};
 for(int i=1;i<=12;i++){G[i]=G0[i];F[i]=S*(i+1)/(2*i);}

 F[13]=53846153;G[13]=53862093; F[14]=53571428;

 // Coefficients from SharpFourteen.txt.
 const I coef[][4]={
   {3,7,64066666,59977740},
   {3,8,64866666,58313333},
   {3,9,65166666,57122857},
   {3,10,65366666,56230000},
   {3,11,65366666,55535555},
   {4,7,60700000,59980000},
   {4,8,61300000,58313333},
   {4,9,61500000,57120641},
   {4,10,61700000,56230000},
   {4,11,61700000,55535555},
   {5,7,58400000,59947346},
   {5,8,58900000,58313333},
   {5,9,59300000,57097910},
   {5,10,59500000,56230000},
   {5,11,59500000,55535555},
   {6,7,56633333,59980000},
   {6,8,57133333,58313333},
   {6,9,57433333,57122857},
   {6,10,57733333,56225161},
   {6,11,57933333,55508205},
 };
 for(auto& r:coef){K[r[0]][r[1]]=r[2]; L0[r[0]][r[1]]=r[3];}
 I pf[]={61257186,59070461,57429749,56215587,55257141};
 for(int i=0;i<5;i++)profile[7+i]=pf[i];
 I profiles[16][32]={};
 for(int k=7;k<=12;k++){
   printf("k %d",k);
   for(int t=0;t<=10;t+=2){
     C=t*1000000LL;
     auto one=[](int j){
        I f=F[j],u=max(0LL,2*f-S-C);
        return f-(u*u+4*f-1)/(4*f);
     };
     I m3=min({bound(k,3,true),pairbound(k-1,true),one(k-3)});
     I m4=min({bound(k,4),bound(k-1,3),bound(k-2,2),one(k-4)});
     profiles[k][t]=min(m3,m4);
     printf(" %lld",profiles[k][t]);
   }
   puts("");fflush(stdout);
 }
 C=0;
 for(int j=2;j<=8;j++)for(int k=max(j+1,7);k<=12;k++){
  int want=130+40*j+12*(10-k);
  useProfile=true; case1(j,k,want); useProfile=false; case2(j,k,want);
  I best=0;
  for(int t=0;t<=10;t+=2){
    I c=t*1000000LL;
    I a=F[j]-(c+j-1)/j-(c*c+4*F[j-1]-1)/(4*F[j-1]);
    I b=profiles[k][t]; assert(7*(S-G[j])>=16*c);
    I value=a*want+b*1000;
    if(value>best){best=value;Xa[j][k]=a;Xb[j][k]=b;}
  }
  Ya[j][k]=G[j];Yb[j][k]=profiles[k][0];
  active[j][k]=true;

  auto check=[&](I a,I b){
    printf(" %lld %lld",a,b);
    assert(a>=0 && a<=S && b>=F[k] && b<=S && a+b>=108000000);
  };
  printf("pair %d %d",j,k);
  check(Wa[j][k], Wb[j][k]); if(j>=3)check(Ta[j][k],Tb[j][k]);else printf(" 0 0");
  check(Xa[j][k], Xb[j][k]); check(Ya[j][k],Yb[j][k]); puts("");fflush(stdout);
 }
 assert(!useProfile);
 newP=true;init();
 // Universal m>=3, one positive edge with .54 on each side on average.
 I f=54000000, u=2*f-S;
 I one=f-(u*u+4*f-1)/(4*f)-(71*S+8*HB*HB-1)/(8*HB*HB);
 printf("reduced to 1 %lld\n",one);
 I m2=pairbound(15);printf("m2 %lld\n",m2); fflush(stdout);
 I m3=reduce2(HB);printf("reduced to 2 %lld\n",m3);fflush(stdout);
 I far=bound(15,2);printf("far %lld\n",far);fflush(stdout);
 I near=bound(15,3);printf("near %lld\n",near);
 I g=min({one,m2,m3,far,near,F[14]});
 printf("certified multi %lld\n",g);
 assert(g*15>8*S);
}
