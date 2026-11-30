#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using U = std::uint64_t;
struct Edge { U d, scale, value; };
U scale(U x) { U d=10; while(x>=d)d*=10; return d; }
bool prime(U p) {
    if(p<2 || p%2==0) return p==2;
    for(U i=3;i<=p/i;i+=2) if(p%i==0) return false;
    return true;
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    unsigned lo=std::stoul(argv[1]), limit=std::stoul(argv[2]);
    if(!lo || lo>limit || limit>100000000) return 2;
    std::vector<unsigned> sp(limit+1);
    for(unsigned p=2;p<=limit/p;p++) if(!sp[p])
        for(unsigned j=p*p;j<=limit;j+=p) if(!sp[j])sp[j]=p;
    std::vector<U> ds; std::vector<Edge> es;
    U checked=0;
    for(unsigned m=lo;m<=limit;m++) {
        ds.assign(1,1); es.clear();
        for(unsigned v=m;v>1;) {
            unsigned p=sp[v]?sp[v]:v;
            size_t k=ds.size(); U pow=1;
            do {pow*=p;v/=p;for(size_t i=0;i<k;i++)ds.push_back(ds[i]*pow);}while(v%p==0);
        }
        U D=scale(m), A=0;
        for(U d:ds) {U s=scale(d), value=d*(D/s);A+=value;es.push_back({d,s,value});}
        std::sort(es.begin(),es.end(),[](Edge a,Edge b){return a.scale*b.d < b.scale*a.d;});
        U C=10*A, lower_num=1, lower_den=1;
        for(size_t i=0;i<es.size();) {
            auto e=es[i]; U hi=e.scale,den=e.d;
            // A/D + t*C/(10D), with lower_num/lower_den <= t < hi/den.
            using W=__uint128_t;
            U first=(W(10*A)*lower_den+W(C)*lower_num+W(10*D)*lower_den-1)/(W(10*D)*lower_den);
            U past=(W(10*A)*den+W(C)*hi+W(10*D)*den-1)/(W(10*D)*den);
            for(U z=first;z<past;z++) {
                U num=10*(z*D-A),g=std::gcd(num,C),d=C/g;
                while(d%10==0)d/=10;
                if(d!=1)continue;
                U p=num/g;
                if(p>1 && m%p!=0 && prime(p)) {
                    ++checked;
                    std::cout<<m<<" "<<p<<" "<<z<<"\n";
                }
            }
            lower_num=hi; lower_den=den;
            do { C-=9*es[i].value; ++i; } while(i<es.size() && es[i].scale*den==hi*es[i].d);
        }
        if(m%1000000==0)std::cerr<<"m="<<m<<"\n";
    }
    std::cerr<<"hits="<<checked<<"\n";
}
