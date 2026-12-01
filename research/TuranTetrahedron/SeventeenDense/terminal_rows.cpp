// Enumerate links satisfying a prescribed edge count and lower degree bounds and avoiding the triangles
// of an input triple family, assigning one complete neighbourhood at a time.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <functional>
#include <string>
#include <vector>

constexpr int maxN = 16;
using Mask = uint32_t;
using Rows = std::array<Mask,maxN>;
using Degrees = std::array<int,maxN>;
constexpr Mask bit(int v) { return Mask{1} << v; }

struct Search {
    std::array<Rows,maxN> third{};
    int n;
    std::function<void(const Rows&)> emit;
    Rows selected{};

    void visit(Mask active, const Rows &allowed, const Degrees &want, int edges) {
        int deficit=0,room=0;
        for(Mask a=active;a;a&=a-1){
            int i=std::countr_zero(a);
            deficit+=want[i];room+=std::popcount(allowed[i]&active);
        }
        if(2*edges<deficit || 2*edges>room) return;
        int slack=2*edges-deficit;
        if (!active) {
            emit(selected);
            return;
        }
        int best = -1, ways = std::numeric_limits<int>::max();
        Mask forced = 0, choices = 0;
        int minDegree=0,maxDegree=0;
        for (Mask left=active;left;left&=left-1) {
            int i=std::countr_zero(left);
            Mask available=allowed[i]&active, must=0;
            for (Mask a=available;a;a&=a-1) {
                int j=std::countr_zero(a);
                if (want[j]==0 && slack==0) available &= ~bit(j);
                else if (want[j]>0 && want[j]==std::popcount(allowed[j]&active)) must|=bit(j);
            }
            int opt=std::popcount(available^must), forcedSize=std::popcount(must);
            int lo=std::max(want[i],forcedSize),hi=std::min({edges,want[i]+slack,std::popcount(available)});
            if(lo>hi) return;
            int count=0, coeff=1;
            for(int k=0;k<=opt;++k){
                if(lo<=k+forcedSize && k+forcedSize<=hi) count+=coeff;
                coeff=coeff*(opt-k)/(k+1);
            }
            if (count<ways) {
                best=i;ways=count;forced=must;choices=available^must;minDegree=lo;maxDegree=hi;
            }
        }
        Mask remaining=active^bit(best);
        auto assign = [&](Mask neighbours) {
            Degrees next=want;
            Rows permitted=allowed;
            for (Mask a=neighbours;a;a&=a-1) {
                int j=std::countr_zero(a);
                next[j]=std::max(0,next[j]-1);
                permitted[j] &= ~(third[best][j]&neighbours);
            }
            selected[best]|=neighbours;
            for (Mask a=neighbours;a;a&=a-1) selected[std::countr_zero(a)]|=bit(best);
            visit(remaining,permitted,next,edges-std::popcount(neighbours));
            for (Mask a=neighbours;a;a&=a-1) selected[std::countr_zero(a)]^=bit(best);
            selected[best]^=neighbours;
        };
        auto choose = [&](auto &&self,Mask rest,int needed,Mask chosen)->void {
            if (needed==0) { assign(forced|chosen);return; }
            while (std::popcount(rest)>=needed) {
                Mask x=rest&-rest;
                rest^=x;
                self(self,rest,needed-1,chosen|x);
            }
        };
        for(int k=minDegree;k<=maxDegree;++k) choose(choose,choices,k-std::popcount(forced),0);
    }
};
using Triple=std::array<int,3>;
using Family=std::vector<Triple>;
bool enumerate(int n,const Family &base,int target,const std::function<void(const Rows&)> &emit) {
    int need=target-static_cast<int>(base.size());
    if(need<0 || need>n*(n-1)/2) return true;
    Search solver;
    solver.n=n;solver.emit=emit;
    Degrees want{};
    want.fill(need);
    for(auto [a,b,c]:base) {
        if(!(0<=a && a<b && b<c && c<n) || (solver.third[a][b]&bit(c))) return false;
        solver.third[a][b]|=bit(c);solver.third[a][c]|=bit(b);
        solver.third[b][a]|=bit(c);solver.third[b][c]|=bit(a);
        solver.third[c][a]|=bit(b);solver.third[c][b]|=bit(a);
        --want[a];--want[b];--want[c];
    }
    Mask all=bit(n)-1;
    Rows allowed{};
    for(int i=0;i<n;++i) {allowed[i]=all^bit(i);want[i]=std::max(want[i],0);}
    solver.visit(all,allowed,want,need);
    return true;
}
int main(int argc,char **argv) {
    // With no arguments use the same single-parent link format as links.cpp.
    if(argc==1) {
        int n,m,target;
        if(!(std::cin>>n>>m>>target) || n<3 || n>maxN || m<0 || m>n*(n-1)*(n-2)/6) return 2;
        Family base(m);
        for(auto &[a,b,c]:base) if(!(std::cin>>a>>b>>c)) return 2;
        bool valid=enumerate(n,base,target,[&](const Rows &link){
            int index=0;
            for(int i=0;i<n;++i) for(int j=i+1;j<n;++j,++index)
                if(!(link[i]&bit(j))) std::cout<<index<<' ';
            std::cout<<'\n';
        });
        return valid?0:2;
    }
    if(argc!=4 && argc!=5) return 2;
    int n=std::stoi(argv[1]), m=std::stoi(argv[2]), target=std::stoi(argv[3]);
    int last=argc==5?std::stoi(argv[4]):-1;
    if(n<3 || n+(last>=0)>maxN || m<1 || m>n*(n-1)*(n-2)/6) return 2;
    int first;
    while(std::cin>>first) {
        Family base(m);
        for(int i=0;i<m;++i){
            auto &[a,b,c]=base[i];
            if(i==0) a=first; else if(!(std::cin>>a)) return 2;
            if(!(std::cin>>b>>c)) return 2;
        }
        uint64_t one=0,two=0;
        if(!enumerate(n,base,target,[&](const Rows &links){
            ++one;
            if(last<0) return;
            Family child=base;
            for(int i=0;i<n;++i) for(int j=i+1;j<n;++j)
                if(links[i]&bit(j)) child.push_back({i,j,n});
            if(!enumerate(n+1,child,last,[&](const Rows&){++two;})) std::exit(2);
        })) return 2;
        std::cout<<one<<' '<<two<<'\n';
    }
    return std::cin.eof()?0:2;
}
