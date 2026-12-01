// Enumerate links satisfying prescribed degrees and avoiding the triangles
// of an input triple family, assigning one complete neighbourhood at a time.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>

constexpr int n = 17;
using Mask = uint32_t;
using Rows = std::array<Mask,n>;
using Degrees = std::array<int,n>;
constexpr Mask bit(int v) { return Mask{1} << v; }

struct Search {
    std::array<Rows,n> third{};
    Rows selected{};

    void visit(Mask active, const Rows &allowed, const Degrees &want) {
        if (!active) {
            for (int i=0;i<n;++i) std::cout << selected[i] << (i+1==n?'\n':' ');
            return;
        }
        int best = -1, ways = std::numeric_limits<int>::max();
        Mask forced = 0, choices = 0;
        for (Mask left=active;left;left&=left-1) {
            int i=std::countr_zero(left);
            Mask available=allowed[i]&active, must=0;
            for (Mask a=available;a;a&=a-1) {
                int j=std::countr_zero(a);
                if (want[j]==0) available &= ~bit(j);
                else if (want[j]==std::popcount(allowed[j]&active)) must|=bit(j);
            }
            int opt=std::popcount(available^must), k=want[i]-std::popcount(must);
            if (k<0 || k>opt) return;
            int count=1;
            for (int j=1;j<=std::min(k,opt-k);++j) count=count*(opt-j+1)/j;
            if (count<ways) {
                best=i;ways=count;forced=must;choices=available^must;
            }
        }
        Mask remaining=active^bit(best);
        auto assign = [&](Mask neighbours) {
            Degrees next=want;
            Rows permitted=allowed;
            for (Mask a=neighbours;a;a&=a-1) {
                int j=std::countr_zero(a);
                --next[j];
                permitted[j] &= ~(third[best][j]&neighbours);
            }
            selected[best]|=neighbours;
            for (Mask a=neighbours;a;a&=a-1) selected[std::countr_zero(a)]|=bit(best);
            visit(remaining,permitted,next);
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
        choose(choose,choices,want[best]-std::popcount(forced),0);
    }
};
int main() {
    int m;
    if (!(std::cin>>m) || m!=405) return 2;
    Search solver;
    Degrees want;
    want.fill(81);
    for (int j=0;j<m;++j) {
        int a,b,c;
        if (!(std::cin>>a>>b>>c) || !(0<=a && a<b && b<c && c<n)
            || (solver.third[a][b]&bit(c))) return 2;
        solver.third[a][b]|=bit(c);solver.third[a][c]|=bit(b);
        solver.third[b][c]|=bit(a);solver.third[b][a]|=bit(c);
        solver.third[c][a]|=bit(b);solver.third[c][b]|=bit(a);
        --want[a];--want[b];--want[c];
    }
    constexpr Mask all=(bit(n)-1);
    Rows allowed;
    for(int v=0;v<n;++v) allowed[v]=all^bit(v);
    solver.visit(all,allowed,want);
}
