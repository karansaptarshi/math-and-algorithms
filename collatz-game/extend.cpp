// Extend finite game certificates using only terminal outcomes already certified.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_map>
#include <vector>
using U=uint64_t;
struct Vertex {uint16_t rank=0;uint8_t failed_depth=0;};
std::vector<uint16_t> base;
std::unordered_map<U,Vertex> extension;
U calls=0;
U odd(U n){return n>>__builtin_ctzll(n);}
uint16_t known(U n) {
    if(n/2<base.size() && base[n/2])return base[n/2];
    auto it=extension.find(n);return it==extension.end()?0:it->second.rank;
}
uint16_t prove(U n,unsigned depth){
    ++calls;
    if(auto value=known(n))return value;
    if(!depth || n>(std::numeric_limits<U>::max()-1)/3)return 0;
    auto it=extension.find(n);
    if(it!=extension.end() && it->second.failed_depth>=depth)return 0;
    std::array<U,2> c={odd(3*n-1),odd(3*n+1)};
    if(c[1]<c[0])std::swap(c[0],c[1]);
    std::array<uint16_t,2> v={known(c[0]),known(c[1])};
    auto remember=[&](uint16_t r){extension[n].rank=r;return r;};
    for(auto a:v)if(a%2)return remember(a+1);
    for(size_t j=0;j<2;++j) {
        if(!v[j])v[j]=prove(c[j],depth-1);
        if(v[j]%2)return remember(v[j]+1);
    }
    if(v[0] && v[1])return remember(1+std::max(v[0],v[1]));
    extension[n].failed_depth=std::max<unsigned>(depth,extension[n].failed_depth);
    return 0;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    const U limit=std::stoull(argv[1]);std::ifstream f(argv[2],std::ios::binary|std::ios::ate);
    if(!f)return 3;
    auto bytes=f.tellg();base.resize(size_t(bytes)/2);f.seekg(0);f.read(reinterpret_cast<char*>(base.data()),bytes);
    std::string path=argv[3];std::vector<U> unresolved;
    for(U n=1;n<=limit;n+=2)if(!known(n))unresolved.push_back(n);
    auto initial=unresolved.size();std::ofstream log(path+"-log.csv");log<<"depth,unresolved,extra_states,calls\n";
    for(unsigned d=3;d<=90 && !unresolved.empty();d+=3){
        std::vector<U> next;
        for(auto n:unresolved)if(!prove(n,d))next.push_back(n);
        unresolved=std::move(next);log<<d<<","<<unresolved.size()<<","<<extension.size()<<","<<calls<<std::endl;
        std::cout<<"depth "<<d<<" remaining "<<unresolved.size()<<" states "<<extension.size()<<std::endl;
        if(extension.size()>6000000)break;
    }
    std::ofstream out(path+"-proof.bin",std::ios::binary);U added=0;
    for(auto const& [n,s]:extension)if(s.rank) {
        out.write(reinterpret_cast<const char*>(&n),sizeof(n));
        out.write(reinterpret_cast<const char*>(&s.rank),sizeof(s.rank));++added;
    }
    std::ofstream report(path+".json");
    report<<"{\"through\":"<<limit<<",\"unresolved_before\":"<<initial<<",\"unresolved_after\":"<<unresolved.size()
          <<",\"first_unresolved\":"<<(unresolved.empty()?0:unresolved[0])<<",\"additional_certified_positions\":"<<added<<"}\n";
}
