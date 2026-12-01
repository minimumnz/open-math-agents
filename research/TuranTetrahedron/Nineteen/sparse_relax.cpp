#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

constexpr int n=15;
using Row=std::array<int,n>;
using Table=std::array<Row,n>;
using Triple=std::array<int,3>;
struct Core {
    std::vector<Triple> triples;
    Row degree{};
    Table co{};

    bool survives(int cap,bool restoredEdge) const {
        const int pairTotal=30-2*restoredEdge;
        const int linkTotal=183+restoredEdge;
        Row bmin{},bmax{};
        Table low{},high{};
        for(int i=0;i<n;++i) {
            bmax[i]=std::min(3,degree[i]+3*cap-81);
            for(int j=0;j<n;++j) if(i!=j) high[i][j]=std::min(3,cap-co[i][j]);
        }
        bool changed=true;
        while(changed) {
            changed=false;
            auto lower=[&](int &x,int y){if(y>x){x=y;changed=true;}};
            auto upper=[&](int &x,int y){if(y<x){x=y;changed=true;}};
            int blo=std::accumulate(bmin.begin(),bmin.end(),0);
            int bhi=std::accumulate(bmax.begin(),bmax.end(),0);
            Row lev{},hev{};
            for(int i=0;i<n;++i) {
                lev[i]=std::accumulate(low[i].begin(),low[i].end(),0);
                hev[i]=std::accumulate(high[i].begin(),high[i].end(),0);
            }
            int elo=std::accumulate(lev.begin(),lev.end(),0)/2;
            int ehi=std::accumulate(hev.begin(),hev.end(),0)/2;
            if(blo>pairTotal || bhi<pairTotal || elo>linkTotal || ehi<linkTotal) return false;
            for(int i=0;i<n;++i) {
                lower(bmin[i],pairTotal-bhi+bmax[i]);
                upper(bmax[i],pairTotal-blo+bmin[i]);
                lower(bmin[i],81-degree[i]-hev[i]);
                upper(bmax[i],81-degree[i]-lev[i]);
                if(bmin[i]>bmax[i]) return false;
            }
            for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
                int l=low[i][j],h=high[i][j];
                lower(low[i][j],std::max({linkTotal-ehi+h,81-degree[i]-bmax[i]-hev[i]+h,
                                                81-degree[j]-bmax[j]-hev[j]+h}));
                upper(high[i][j],std::min({linkTotal-elo+l,81-degree[i]-bmin[i]-lev[i]+l,
                                               81-degree[j]-bmin[j]-lev[j]+l}));
                int bsum=bmin[i]+bmin[j];
                upper(high[i][j],3-(bsum>=4)-(bsum==6));
                int limit=low[i][j]>=3?3:low[i][j]>=2?5:6;
                upper(bmax[i],limit-bmin[j]);
                upper(bmax[j],limit-bmin[i]);
                low[j][i]=low[i][j];high[j][i]=high[i][j];
                if(low[i][j]>high[i][j]) return false;
            }
            for(auto [a,b,c]:triples) {
                upper(high[a][b],6-low[a][c]-low[b][c]);
                upper(high[a][c],6-low[a][b]-low[b][c]);
                upper(high[b][c],6-low[a][b]-low[a][c]);
                high[b][a]=high[a][b];high[c][a]=high[a][c];high[c][b]=high[b][c];
            }
        }
        return true;
    }
};
int main(int argc,char **argv) {
    if(argc!=1 && argc!=3) return 2;
    int cap=argc==3?std::stoi(argv[1]):10;
    int restored=argc==3?std::stoi(argv[2]):0;
    if(cap<0 || cap>16 || (restored!=0 && restored!=1)) return 2;
    int a,pass=0,total=0;
    while(std::cin>>a) {
        Core core;
        for(int i=0;i<273;++i) {
            int b,c;
            if(i && !(std::cin>>a)) return 2;
            if(!(std::cin>>b>>c) || !(0<=a && a<b && b<c && c<n)) return 2;
            core.triples.push_back({a,b,c});
            ++core.degree[a];++core.degree[b];++core.degree[c];
            ++core.co[a][b];++core.co[b][a];++core.co[a][c];++core.co[c][a];++core.co[b][c];++core.co[c][b];
        }
        pass+=core.survives(cap,restored);
        ++total;
    }
    std::cout << total << ' ' << pass << '\n';
}
