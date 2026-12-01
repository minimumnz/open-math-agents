// Enumerate the missing pairs in a link of prescribed size.  Each input edge
// is a triangle, and at least one of its three pairs must be missing.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = __uint128_t;
static int pop(Mask x) {
    return std::popcount(static_cast<uint64_t>(x)) +
           std::popcount(static_cast<uint64_t>(x >> 64));
}
static int first(Mask x) {
    auto lo = static_cast<uint64_t>(x);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<uint64_t>(x >> 64));
}
struct Search {
    int pairs, limit, vertices, minMissing;
    bool regular;
    std::array<Mask,16> star{};
    std::array<int,16> cap{};
    Mask universe;
    std::vector<Mask> clauses;
    uint64_t nodes = 0;
    void emit(Mask missing) {
        bool initial = true;
        while (missing) {
            if (!initial) std::cout << ' ';
            std::cout << first(missing);
            missing &= missing-1;
            initial = false;
        }
        std::cout << '\n';
    }
    void complete(Mask missing, Mask available, int needed) {
        for (int i=0;i<vertices;++i)
            if (pop(missing & star[i]) > cap[i]) return;
        if (needed == 0) {
            for (int i=0;i<vertices;++i) if (pop(missing & star[i]) < minMissing) return;
            emit(missing); return;
        }
        while (pop(available) >= needed) {
            Mask bit = available & -available;
            available ^= bit;
            complete(missing | bit, available, needed-1);
        }
    }
    void visit(Mask missing, Mask used, int left) {
        ++nodes;
        // Exact old-vertex degrees follow from regularity of the child.
        // A saturated star forces present pairs; a star needing every
        // available pair forces omissions. Iterate to a fixed point.
        bool changed;
        do {
            changed = false;
            for (int i=0; i<vertices; ++i) {
                Mask available = star[i] & ~(used | missing);
                int required = cap[i] - pop(star[i] & missing);
                int room = pop(available);
                int low = (regular ? cap[i] : minMissing) - pop(star[i] & missing);
                if (required < 0 || low > room) return;
                if (!room) continue;
                if (required == 0) {
                    used |= available;
                    changed = true;
                } else if (low == room) {
                    missing |= available;
                    left -= room;
                    if (left < 0) return;
                    changed = true;
                }
            }
        } while (changed);
        // The new vertex has minimum degree in the child. Thus each old
        // vertex can lose at most cap[i] pairs of its link star.
        int remainingCapacity=0;
        for(int i=0;i<vertices;++i){
            int allowed=cap[i]-pop(star[i]&missing);
            if(allowed<0) return;
            if(allowed==0) used|=star[i]&~missing;
            remainingCapacity+=std::min(allowed,pop(star[i]&~(used|missing)));
        }
        if(remainingCapacity<2*left || left > pairs-pop(missing|used)) return;
        std::array<int,128> freq{};
        std::array<std::vector<Mask>,4> by_size;
        for (Mask clause : clauses) {
            if (clause & missing) continue;
            Mask choices = clause & ~used;
            if (!choices || left == 0) return;
            by_size[pop(choices)].push_back(choices);
            for (Mask a=choices; a; a &= a-1) ++freq[first(a)];
        }
        Mask packed = 0, branch = 0;
        int count = 0;
        for (int i=1; i<=3; ++i) {
            int score = -1;
            for (Mask c : by_size[i]) {
                if (!(packed & c)) {
                    packed |= c;
                    if (++count > left) return;
                }
                if (!branch || score >= 0) {
                    int cur = 0;
                    for (Mask a=c; a; a &= a-1) cur += freq[first(a)];
                    if (cur > score) { score=cur; branch=c; }
                }
            }
        }
        if (!branch) { complete(missing, universe & ~(missing|used), left); return; }
        while (branch) {
            int best = first(branch);
            for (Mask a=branch; a; a &= a-1)
                if (freq[first(a)] > freq[best]) best=first(a);
            Mask bit=Mask(1)<<best;
            visit(missing|bit,used,left-1);
            used |= bit;
            branch ^= bit;
        }
    }
};
int main() {
    int n,m,t;
    if (!(std::cin >> n >> m >> t) || n<3 || n>16) return 2;
    const char *arg=std::getenv("PAIR_BOUND");
    if (!arg) return 2;
    int k=std::atoi(arg);
    if ((k!=9 && k!=10) || !((n==14 && m==210+k && t==273) || (n==15 && m==273 && t==336))) return 2;
    Search s;
    s.pairs=n*(n-1)/2;
    s.limit=s.pairs-(t-m);
    s.vertices=n;
    s.regular=n==15;
    s.minMissing=n-1-k;
    std::array<int,120> codegree{};
    s.cap.fill(n-1-(t-m));
    if (s.limit<0 || s.limit>s.pairs) return 0;
    s.universe=(Mask(1)<<s.pairs)-1;
    int idx[16][16]{},z=0;
    for (int a=0;a<n;++a) for (int b=a+1;b<n;++b) {idx[a][b]=z; s.star[a]|=Mask(1)<<z; s.star[b]|=Mask(1)<<z; ++z;}
    for (int i=0;i<m;++i) {
        int a,b,c;
        if (!(std::cin>>a>>b>>c) || !(0<=a && a<b && b<c && c<n)) return 2;
        ++codegree[idx[a][b]]; ++codegree[idx[a][c]]; ++codegree[idx[b][c]];
        ++s.cap[a]; ++s.cap[b]; ++s.cap[c];
        s.clauses.push_back((Mask(1)<<idx[a][b])|(Mask(1)<<idx[a][c])|(Mask(1)<<idx[b][c]));
    }
    Mask forced=0;
    for (int i=0;i<s.pairs;++i) {
        if (codegree[i]>k) return 0;
        if (codegree[i]==k) forced |= Mask(1)<<i;
    }
    if (s.limit>=pop(forced)) s.visit(forced,0,s.limit-pop(forced));
    std::cerr << s.nodes << '\n';
}
