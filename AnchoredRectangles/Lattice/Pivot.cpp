#include <algorithm>
#include <iostream>
#include <set>
#include <vector>
using namespace std;

using State = pair<int,int>;
const int N=60;
vector<State> dp[N+1][N+1];
int L[N+1][N+1];

void insertPair(vector<State>& v,int a,int b){
    for(auto s:v)if(s.first<=a&&s.second<=b)return;
    for(size_t i=0;i<v.size();){
        if(v[i].first>=a&&v[i].second>=b){
            v[i]=v.back();v.pop_back();
        }else ++i;
    }
    v.emplace_back(a,b);
}

int solve(int w,int h){
    int bound=w*h;
    for(int t=1;t<w;t++)bound=min(bound,L[t][h]+L[w-t][h]);
    for(int t=1;t<h;t++)bound=min(bound,L[w][t]+L[w][h-t]);
    set<int> areas;
    for(int x=1;x<=w;x++)for(int y=1;y<=h;y++)areas.insert(x*y);
    for(int a:areas){
        if(a>=bound)break;
        if(a<w)continue;
        dp[0][h]={{0,0}};
        for(int X=1;X<=w;X++){
            for(int Y=(X==w?0:1);Y<(X==w?1:h)&&X*(Y+1)<=a;Y++){
                auto& dest=dp[X][Y];
                dest.clear();
                for(int y=Y+1;y<=min(h,a/X);y++){
                    for(int x=(y==h?0:1);x<(y==h?1:X);x++){
                        if(x*(y+1)>a)continue;
                        for(auto [v,m]:dp[x][y]){
                            int V=v+L[X-x][h-y];
                            int M=max(m+L[w-X][y-Y],V+L[w-X][h-Y]);
                            if(a+M<bound)insertPair(dest,V,M);
                        }
                    }
                }
            }
        }
        for(auto s:dp[w][0])bound=min(bound,a+s.second);
    }
    return bound;
}
int main(int argc,char**argv){
    int cap=argc>1?stoi(argv[1]):36;
    if(cap<1||cap>N)return 1;
    for(int w=1;w<=cap;w++){
        for(int h=1;h<=w;h++)L[w][h]=L[h][w]=solve(w,h);
        cout<<w<<" "<<L[w][w]<<" "<<w*(w+1)/2<<" "<<2*L[w][w]-w*w<<endl;
    }
}
