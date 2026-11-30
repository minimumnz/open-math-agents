// Independent certificate checker. Every possible single-overlap extension of
// every supplied matrix must be represented, starting with the empty matrix.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <stdexcept>
#include <unordered_set>
using Matrix=std::array<std::uint32_t,4>;
using Points=std::array<unsigned char,64>;
struct Hash {
  std::size_t operator()(const Matrix& m) const{
    std::size_t z=0;
    for(auto v:m)z^=std::size_t(v)+0x9e3779b97f4a7c15ULL+(z<<6)+(z>>2);
    return z;
  }
};
Matrix canonical(Matrix f){
  if(f[1]>f[2])std::swap(f[1],f[2]);
  if(f[0]>f[3])std::swap(f[0],f[3]);
  return f;
}
struct Partition{
  Points parent;
  Partition(){std::iota(parent.begin(),parent.end(),0);}
  int find(int a){while(a!=parent[a]){parent[a]=parent[parent[a]];a=parent[a];}return a;}
  void join(int a,int b){int x=find(a),y=find(b);if(x!=y)parent[x]=y;}
  void overlap(int m,int t,int l){for(int j=0;j<l;++j)join((t/2)*m+m-l+j,(t%2)*m+j);}
};
Matrix read_matrix(const Points& w,int m){
  Matrix f{};
  for(int t=0;t<4;++t)for(int l=1;l<m;++l){
    bool hit=true;for(int j=0;j<l && hit;++j)hit=w[(t/2)*m+m-l+j]==w[(t%2)*m+j];
    if(hit)f[t]|=std::uint32_t(1)<<(l-1);
  }
  return f;
}
int main(int argc,char**argv){
  if(argc!=3)return 2;
  int m=std::atoi(argv[1]);if(m<1 || m>32)return 2;
  std::ifstream in(argv[2],std::ios::binary);if(!in)return 1;
  std::unordered_set<Matrix,Hash> systems;
  std::array<std::uint64_t,2> pair;
  while(in.read((char*)pair.data(),sizeof(pair))){
    if(pair[0]==pair[1])throw std::runtime_error("equal words");
    Points w{};for(int i=0;i<2*m;++i)w[i]=(pair[i/m]>>(2*(i%m)))&3;
    if(!systems.insert(canonical(read_matrix(w,m))).second)throw std::runtime_error("duplicate");
  }
  if(in.gcount() || !in.eof() || !systems.count(Matrix{}))throw std::runtime_error("missing root or truncated file");
  for(const Matrix &f:systems){
    Partition required;
    for(int t=0;t<4;++t)for(int l=1;l<m;++l)
      if(f[t]&(std::uint32_t(1)<<(l-1)))required.overlap(m,t,l);
    for(int t=0;t<4;++t)for(int l=1;l<m;++l)if(!(f[t]&(std::uint32_t(1)<<(l-1)))){
      Partition ext=required;ext.overlap(m,t,l);
      Points labels{};for(int j=0;j<2*m;++j)labels[j]=ext.find(j);
      if(std::equal(labels.begin(),labels.begin()+m,labels.begin()+m))continue;
      if(!systems.count(canonical(read_matrix(labels,m))))throw std::runtime_error("missing extension");
    }
  }
  std::printf("verified %d %zu\n",m,systems.size());
}
