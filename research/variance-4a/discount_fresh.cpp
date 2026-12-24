// Independent exact discount histogram: explicit rows and cells, canonical
// lexicographic row/column permutations, 832-bit checked nonnegative counts.
// 15 tagged clauses; exact mixture from pinned 4a parameters.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using U=uint64_t;using W=unsigned __int128;
using Row=std::array<unsigned char,3>;using State=std::array<Row,3>;
constexpr U P=34246804710903ULL,Q=112371804710903ULL,DEN=27ULL*Q;
struct Big{
 std::array<U,13> a{};
 void accum(const Big&b,U m){
  W carry=0;for(int i=0;i<13;i++){W v=(W)b.a[i]*m+a[i]+carry;a[i]=(U)v;carry=v>>64;}
  if(carry)throw std::runtime_error("overflow");
 }
 bool operator==(const Big&b)const{return a==b.a;}
 std::string tohex()const{
  static const char* hs="0123456789abcdef";std::string s;
  for(int i=12;i>=0;i--)for(int j=15;j>=0;j--){
    unsigned n=(a[i]>>(4*j))&15U;if(n||!s.empty())s+=hs[n];
  }return s.empty()?"0":s;
 }
};
struct Hash{
 size_t operator()(const State&s) const noexcept{
  U h=0;for(auto&r:s)for(auto x:r)h=h*17U+x;
  h^=h>>23;h*=0x2127599bf4325c37ULL;h^=h>>47;return h;
 }
};
State canonical(State s){for(auto&r:s)std::sort(r.begin(),r.end());std::sort(s.begin(),s.end());return s;}
int minimum(const State&s){int m=15;for(auto&r:s)for(auto x:r)m=std::min(m,(int)x);return m;}
int main(){
 std::unordered_map<State,Big,Hash> curr;Big one;one.a[0]=1;
 curr[State{}]=one;Big den=one;
 for(int n=1;n<=15;n++){
   std::unordered_map<State,Big,Hash> next;
   next.reserve(curr.size()*2+64);
   for(const auto&[X,w]:curr){
    for(int u=0;u<3;u++){
     State S=X;for(int r=0;r<3;r++)if(r!=u)for(int h=0;h<3;h++)S[r][h]++;
     next[canonical(S)].accum(w,9*(Q-P));
    }
    // Raw (u,v,c) enumeration. Unlike the source code we do not eliminate
    // random slopes or prepack rows; each clause acts on all nine cells.
    for(int u=0;u<3;u++)for(int v=0;v<3;v++)for(int c=0;c<3;c++){
     State S=X;for(int r=0;r<3;r++)for(int h=0;h<3;h++)
       S[r][h]+=(r!=u && h!=(v+c*r)%3);
     next[canonical(S)].accum(w,P);
    }
   }
   curr=std::move(next);
   Big nextden;nextden.accum(den,DEN);den=nextden;
   Big total;std::array<Big,16> bins{};
   for(const auto&[X,w]:curr){bins[minimum(X)].accum(w,1);total.accum(w,1);}
   if(!(total==den))throw std::runtime_error("mass mismatch");
   for(int i=0;i<=n;i++)std::cout<<n<<","<<i<<","<<bins[i].tohex()<<","<<den.tohex()<<"\n";
   std::cerr<<"n="<<n<<" states="<<curr.size()<<" mass_ok\n";
 }
}
