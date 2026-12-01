// Independent reference search. Each pair has a ternary assignment. Branch
// on one variable, with forced omissions, a disjoint-clause lower bound, and
// an exact target for the number of omissions.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <functional>
using Bits=std::bitset<120>;
struct Reference {
    std::vector<std::array<int,3>> triples;
    int count, target, vertices;
    std::array<int,16> minOmit{}, maxOmit{};
    std::array<Bits,16> incident{};
    std::function<void(Bits)> emit;
    void finish(Bits const &omitted) const {
        for(int v=0;v<vertices;++v) {
            int missing=(omitted & incident[v]).count();
            if(missing<minOmit[v] || missing>maxOmit[v]) return;
        }
        emit(omitted);
    }
    void walk(Bits omitted, Bits present) const {
        for(int v=0;v<vertices;++v) {
            Bits unset=incident[v] & ~(omitted|present);
            int yes=(incident[v]&omitted).count();
            int room=unset.count();
            if(yes>maxOmit[v] || yes+room<minOmit[v]) return;
            if(yes==maxOmit[v]) present|=unset;
            else if(yes+room==minOmit[v]) omitted|=unset;
        }
        int need=target-static_cast<int>(omitted.count());
        int free=count-static_cast<int>((omitted|present).count());
        if(need<0 || need>free) return;
        if(need==free) {
            for(int i=0;i<count;++i) if(!present[i]) omitted.set(i);
            for(auto const &e:triples)
                if(!omitted[e[0]] && !omitted[e[1]] && !omitted[e[2]]) return;
            finish(omitted); return;
        }
        std::array<int,120> pressure{};
        std::array<Bits,560> pairs{},threes{};
        int n2=0,n3=0;
        for(auto const &e:triples) {
            if(omitted[e[0]] || omitted[e[1]] || omitted[e[2]]) continue;
            if(need==0) return;
            int width=0, last=-1;
            Bits c;
            for(int v:e) if(!present[v]) { ++width;last=v;c.set(v); }
            if(width==0) return;
            if(width==1) { omitted.set(last);walk(omitted,present);return; }
            if(width==2) pairs[n2++]=c; else threes[n3++]=c;
            for(int v:e) if(!present[v]) pressure[v]+=width==2?9:2;
        }
        if(need==0) { finish(omitted); return; }
        Bits disjoint;
        int lower=0;
        for(int j=0;j<n2;++j) if((disjoint & pairs[j]).none()) { disjoint |= pairs[j]; ++lower; }
        for(int j=0;j<n3;++j) if((disjoint & threes[j]).none()) { disjoint |= threes[j]; ++lower; }
        if(lower>need) return;
        if(lower==need) {
            for(int i=0;i<count;++i) if(!omitted[i] && !disjoint[i]) present.set(i);
        }
        int best=-1;
        for(int i=count-1;i>=0;--i) if(!omitted[i] && !present[i] &&
            (best<0 || pressure[i]>pressure[best])) best=i;
        if(best<0) return;
        Bits omitBranch=omitted; omitBranch.set(best); walk(omitBranch,present);
        present.set(best);walk(omitted,present);
    }
};
using Edge=std::array<int,3>;
using Edges=std::vector<Edge>;
int solve(int n,int t,int cap,const Edges& edges,const std::function<void(Bits)>& emit) {
    int m=edges.size();
    Reference r;
    r.vertices=n;
    r.emit=emit;
    std::array<int,16> degree{};
    std::array<int,120> multiplicity{};
    int idx[16][16]{},k=0;
    for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) { idx[i][j]=k; r.incident[i].set(k);r.incident[j].set(k++); }
    r.count=k;r.target=k-(t-m);
    for(const auto &[i,j,l]:edges) {
        for(int v:{i,j,l}) ++degree[v];
        for(int p:{idx[i][j],idx[i][l],idx[j][l]}) ++multiplicity[p];
        r.triples.push_back({idx[i][j],idx[i][l],idx[j][l]});
    }
    for(int v=0;v<n;++v) {
        r.maxOmit[v]=degree[v]+n-1-(t-m);
        r.minOmit[v]=n==15?std::max(n-1-cap,r.maxOmit[v]):n-1-cap;
        if(r.minOmit[v]>r.maxOmit[v]) return 0;
    }
    Bits omit;
    for(int p=0;p<k;++p) {
        if(multiplicity[p]>cap) return 0;
        if(multiplicity[p]==cap) omit.set(p);
    }
    r.walk(omit,{});
    return 0;
}
int main() {
    int k,m;
    if(!(std::cin>>k>>m) || (k!=9 && k!=10) || m!=210+k) return 2;
    Edges base;
    for(int i=0;i<m;++i) {
        int a,b,c;
        if(!(std::cin>>a>>b>>c) || !(0<=a && a<b && b<c && c<14)) return 2;
        base.push_back({a,b,c});
    }
    uint64_t middle=0,full=0;
    solve(14,273,k,base,[&](Bits missing){
        ++middle;
        Edges child=base;
        int bit=0;
        for(int i=0;i<14;++i) for(int j=i+1;j<14;++j,++bit)
            if(!missing[bit]) child.push_back({i,j,14});
        solve(15,336,k,child,[&](Bits){++full;});
    });
    std::cout<<middle<<' '<<full<<'\n';
}
