// Independent exact two-replica moment profile regeneration.
// No packed fields. Collapse each 3x3 slope-conditioned failure table into
// its three row minima once, before adding shared/private tag-one row offsets.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using U=std::uint64_t; using W=unsigned __int128;
using Trip=std::array<int,3>; using Mat=std::array<int,9>;
struct Term{Trip x;U mult;};
void req(bool b,const char* m){if(!b)throw std::runtime_error(m);}
U powu(U x,int n){U v=1;while(n--)v*=x;return v;}
U fac(int n){U v=1;for(int i=2;i<=n;i++)v*=i;return v;}
std::vector<Term> comp(int n){
 std::vector<Term> a;
 for(int i=0;i<=n;i++)for(int j=0;j<=n-i;j++){
  int k=n-i-j; U weight=fac(n)/(fac(i)*fac(j)*fac(k));a.push_back({{i,j,k},weight});
 }
 return a;
}
struct Hist{Trip slopes;U weight;std::vector<Term> minima;};
std::vector<Hist> pre[6];
void collect(const std::vector<int>& slopes,int t,Mat m,std::array<U,216>& counts){
 if(t==(int)slopes.size()){
  Trip lo{6,6,6};
  for(int r=0;r<3;r++)for(int h=0;h<3;h++)lo[r]=std::min(lo[r],m[3*r+h]);
  counts[36*lo[0]+6*lo[1]+lo[2]]++;
  return;
 }
 int c=slopes[t];
 for(int u=0;u<3;u++)for(int v=0;v<3;v++){
  Mat M=m;for(int r=0;r<3;r++)for(int h=0;h<3;h++)
    M[3*r+h]+=((u!=r)&&(h!=(v+c*r)%3));
  collect(slopes,t+1,M,counts);
 }
}
int main(){
 for(int T=0;T<=5;T++)for(auto cc:comp(T)){
  std::vector<int> slopes;for(int i=0;i<3;i++)for(int j=0;j<cc.x[i];j++)slopes.push_back(i);
  std::array<U,216> vals{};collect(slopes,0,Mat{},vals);
  Hist h{cc.x,cc.mult,{}};U total=0;
  for(int z=0;z<216;z++)if(vals[z]){
   h.minima.push_back({{z/36,(z/6)%6,z%6},vals[z]});total+=vals[z];
  }
  req(total==powu(9,T),"slope conditional mass");
  pre[T].push_back(std::move(h));
 }
 unsigned groups=0;unsigned cells=0;
 for(int S=0;S<=12;S++)for(int F=0;F+S<=12;F++)
  for(int T=0;T<=5&&S+F+T<=12;T++){
   std::array<std::array<W,13>,13> out{};
   auto sc=comp(S),fc=comp(F);
   U expected=powu(3,S+2*F+5*T);
   for(auto shared:sc)for(const Hist& h:pre[T]){
    std::array<U,13> bins{};
    for(auto priv:fc)for(auto m:h.minima){
     int minimum=12;
     for(int r=0;r<3;r++)
      minimum=std::min(minimum,m.x[r]+S+F-shared.x[r]-priv.x[r]);
     req(minimum>=0&&minimum<=12,"minimum range");
     bins[minimum]+=priv.mult*m.mult;
    }
    U mass=0;for(U x:bins)mass+=x;
    req(mass==powu(3,F+2*T),"private conditional mass");
    W weight=(W)shared.mult*h.weight;
    for(int i=0;i<=12;i++)if(bins[i])for(int j=0;j<=12;j++)if(bins[j]){
     out[i][j]+=weight*bins[i]*bins[j];
     req(out[i][j]<=expected,"profile overflow");
    }
   }
   W mass=0;
   for(int i=0;i<=12;i++)for(int j=0;j<=12;j++){
    req(out[i][j]==out[j][i],"profile symmetry");mass+=out[i][j];
    if(out[i][j]){std::cout<<S<<","<<F<<","<<T<<","<<i<<","<<j<<","<<(U)out[i][j]<<","<<expected<<"\n";cells++;}
   }
   req(mass==expected,"profile mass");groups++;
  }
 std::cerr<<"groups="<<groups<<" nonzero_cells="<<cells<<" exact_replay_ok\n";
}
