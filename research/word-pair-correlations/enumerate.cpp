// Exhaustive enumeration of closed overlap systems and explicit 4-letter witnesses.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>
using Mask = __uint128_t;
using Labels = std::array<unsigned char,64>;
using Word = std::uint64_t;
struct Shift {int a,b,len;};
struct Pair {Word x,y;};
class Census {
  int m;
  std::vector<Shift> shifts;
  std::mt19937_64 random{0x2c03f2b6};
  std::vector<Word> low;
  std::uint64_t matrices=0,orbits=0,maxtries=0;
  FILE *out;
  static Mask bit(int i) {return Mask(1)<<i;}
  Mask correlation(const Labels &v) const {
    Mask result=0;
    for (int i=0;i<int(shifts.size());++i) {
      auto [a,b,len]=shifts[i];
      if (!std::memcmp(v.data()+a,v.data()+b,len)) result|=bit(i);
    }
    return result;
  }
  Labels impose(Labels v,Shift s) const {
    Labels rep;
    std::iota(rep.begin(),rep.end(),0);
    auto root=[&](int a){while(a!=rep[a]) a=rep[a];return a;};
    for(int j=0;j<s.len;++j) {
      int a=root(v[s.a+j]),b=root(v[s.b+j]); rep[a]=b;
    }
    for(int i=0;i<2*m;++i)v[i]=root(v[i]);
    return v;
  }
  bool realizes(Pair w,Mask target) const {
    if(w.x==w.y)return false;
    Word words[]={w.x,w.y};
    int i=0;
    for(int a=0;a<2;++a)for(int b=0;b<2;++b)for(int k=1;k<m;++k,++i)
      if(((words[a]>>(2*k))==(words[b]&low[m-k]))!=bool(target&bit(i)))return false;
    return true;
  }
  Pair witness(const Labels &v,Mask target) {
    for(std::uint64_t attempt=1;attempt<=200000;++attempt) {
      Word first=random(),second=random();
      Pair w{};
      for(int k=0;k<2*m;++k){
        int a=v[k];
        Word c=((a<32?first:second)>>(2*(a%32)))&3;
        (k<m?w.x:w.y)|=c<<(2*(k%m));
      }
      if(realizes(w,target)){maxtries=std::max(maxtries,attempt);return w;}
    }
    throw std::runtime_error("missing witness");
  }
  bool canonical(Mask f) const {
    Word part[4];
    for(int i=0;i<4;++i)part[i]=Word(f>>(i*(m-1)))&((Word(1)<<(m-1))-1);
    return part[0]<=part[3] && part[1]<=part[2];
  }
  void visit(const Labels &v,Mask f,int start) {
    ++matrices;
    if(canonical(f)) {
      ++orbits;
      // Reversing both words, or swapping their names, realizes every orbit member.
      Pair w=witness(v,f);
      if(out && std::fwrite(&w,sizeof(w),1,out)!=1)throw std::runtime_error("write failed");
    }
    for(int i=start;i<int(shifts.size());++i)if(!(f&bit(i))){
      Labels u=impose(v,shifts[i]);
      if(!std::memcmp(u.data(),u.data()+m,m)) continue;
      Mask g=correlation(u);
      if(!((g^f)&(bit(i)-1))) visit(u,g,i+1);
    }
  }
public:
  explicit Census(int length,FILE *output):m(length),out(output){
    for(int i=0;i<=m;++i)low.push_back(i==32?~Word(0):(Word(1)<<(2*i))-1);
    for(int a=0;a<2;++a)for(int b=0;b<2;++b)for(int k=1;k<m;++k)
      shifts.push_back({a*m+k,b*m,m-k});
  }
  void run(){
    Labels v;std::iota(v.begin(),v.end(),0);
    visit(v,0,0);
    std::printf("%d %llu %llu %llu\n",m,(unsigned long long)matrices,
      (unsigned long long)orbits,(unsigned long long)maxtries);
  }
};
int main(int argc,char**argv){
  if(argc<2 || argc>3)return 2;
  int m=std::atoi(argv[1]);if(m<1 || m>32)return 2;
  FILE* out=argc==3?std::fopen(argv[2],"wb"):nullptr;
  if(argc==3 && !out)return 1;
  Census(m,out).run(); if(out && std::fclose(out))return 1;
}
