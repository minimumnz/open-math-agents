// Enumerate radical supports with a monotone upper bound on their smooth counts.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <numeric>
#include <string>
#include <vector>
using U=__uint128_t;
std::string decimal(U v){
  std::string out;
  do {out.push_back(char('0'+v%10));v/=10;}while(v);
  std::reverse(out.begin(),out.end());return out;
}
struct Smooth {U s,tau;};
struct Candidate {U n,f,rad;};
std::vector<U> primes{2};
U prime_at(unsigned i){
  while(i>=primes.size()){
    U v=primes.back()+1;
    while(true){bool ok=true;for(U p:primes){if(p>v/p)break;if(v%p==0){ok=false;break;}}
      if(ok){primes.push_back(v);break;}++v;}
  }
  return primes[i];
}
U count(const std::vector<U>& P,int k,U x){
  if(k<0)return 1;
  if(k==0 && P[0]==2)return (x>>64)?128-__builtin_clzll(std::uint64_t(x>>64)):64-__builtin_clzll(std::uint64_t(x));
  U total=0;
  for(;x;x/=P[k])total+=count(P,k-1,x);
  return total;
}
void list(const std::vector<U>& P,unsigned i,U limit,U s,U tau,std::vector<Smooth>& out){
  if(i==P.size()){out.push_back({s,tau});return;}
  for(U a=0;;++a){list(P,i+1,limit,s,tau*(a+1),out);
    if(s>limit/P[i])break;
    s*=P[i];}
}
class Block{
  U lo,hi,best;
  std::vector<Candidate> rows;
  bool promising(const std::vector<U>& P,U r,unsigned start,unsigned missing){
    auto Q=P;
    for(unsigned j=0;j<missing;++j){
      U p=prime_at(start+j);if(r>hi/p)return false;
      r*=p;Q.push_back(p);
    }
    return count(Q,int(Q.size())-1,hi/r)>best;
  }
  void visit(std::vector<U>& P,U r,unsigned start,unsigned missing){
    if(!missing){
      std::vector<Smooth> v;list(P,0,hi/r,1,1,v);
      std::sort(v.begin(),v.end(),[](auto a,auto b){return a.s<b.s;});
      U local=best;
      for(std::size_t j=0;j<v.size();++j){U f=j+1-v[j].tau;
        if(f>local && r*v[j].s>lo){rows.push_back({r*v[j].s,f,r});local=f;}}
      return;
    }
    for(unsigned i=start;;++i){
      U p=prime_at(i);if(r>hi/p)break;
      P.push_back(p);bool ok=promising(P,r*p,i+1,missing-1);
      if(ok)visit(P,r*p,i+1,missing-1);
      P.pop_back();if(!ok)break;
    }
  }
public:
  Block(U a,U b,U initial):lo(a),hi(b),best(initial){}
  U run(){
    U rad=1;std::vector<U> P;
    for(unsigned k=1;rad<=hi/prime_at(k-1);++k){rad*=prime_at(k-1);
      if(promising(P,1,0,k))visit(P,1,0,k);}
    std::sort(rows.begin(),rows.end(),[](auto a,auto b){return a.n<b.n;});
    for(auto a:rows)if(a.f>best){
      best=a.f;std::printf("%s %s %s\n",decimal(a.n).c_str(),decimal(a.f).c_str(),decimal(a.rad).c_str());
      if(a.n>18 && a.n/a.rad%a.rad==0){std::fprintf(stderr,"SQUAREFUL RECORD\n");std::exit(3);}
    }
    std::fflush(stdout);return best;
  }
};
int main(int argc,char**argv){
  int maxpow=argc>1?std::atoi(argv[1]):30;if(maxpow<1||maxpow>100)return 1;
  U best=0;std::puts("1 0 1");
  for(int k=1;k<=maxpow;++k){U hi=U(1)<<k;best=Block(hi/2,hi,best).run();
    std::fprintf(stderr,"through 2^%d maximum %llu\n",k,(unsigned long long)best);}
}
