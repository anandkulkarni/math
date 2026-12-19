#include <algorithm>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
// Independent backward evaluation by increasing width+height.
// A state stores (horizontal suffix total, best suffix pivot).
const int n=35;
int g[n+1][n+1];
using Pair=pair<int,int>;
vector<Pair> suffix[n+1][n+1];
int compute(int w,int h){
    int best=w*h;
    for(int i=1;i<h;i++)best=min(best,g[w][i]+g[w][h-i]);
    for(int i=1;i<w;i++)best=min(best,g[i][h]+g[w-i][h]);
    bool present[n*n+1]={};
    for(int i=1;i<=w;i++)for(int j=1;j<=h;j++)present[i*j]=true;
    for(int cap=h;cap<best;cap++){
        if(!present[cap])continue;
        suffix[w][0]={{0,0}};
        for(int y=1;y<=h;y++){
            for(int x=(y==h?0:1);x<(y==h?1:w);x++){
                auto &cur=suffix[x][y];
                cur.clear();
                if((x+1)*y>cap)continue;
                int minM[n*n+1];
                fill(minM,minM+w*h+1,2*n*n);
                for(int u=x+1;u<=w&&u*y<=cap;u++){
                    for(int v=u==w?0:1;v<(u==w?1:y);v++){
                        int col=g[u-x][h-y],row=g[w-u][y-v];
                        for(auto z:suffix[u][v]){
                            int nextH=z.first+row;
                            int nextM=max(z.second+col,nextH+g[w-x][h-y]);
                            minM[nextH]=min(minM[nextH],nextM);
                        }
                    }
                }
                int record=2*n*n;
                for(int i=0;i<=w*h;i++){
                    if(minM[i]<record){record=minM[i];cur.emplace_back(i,record);}
                }
            }
        }
        for(auto z:suffix[0][h])best=min(best,cap+z.second);
    }
    return best;
}
int main(){
    for(int s=2;s<=2*n;s++){
        for(int w=max(1,s-n);w<=s/2;w++){
            int h=s-w;
            g[h][w]=g[w][h]=compute(w,h);
            if(w==h)cout<<w<<" "<<g[w][w]<<" "<<w*(w+1)/2<<" "<<2*g[w][w]-w*w<<endl;
        }
    }
}
