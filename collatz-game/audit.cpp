// Independent single-pass proof checker. A certified move must strictly decrease the witness rank.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint64_t;
U child(U n) {while(!(n%2))n/=2;return n;}
int main(int argc,char **argv) {
    if(argc!=4)return 2;
    U prefix=std::stoull(argv[1]);std::ifstream raw(argv[2],std::ios::binary|std::ios::ate);
    if(!raw)return 2;
    auto len=raw.tellg();std::vector<uint16_t> table(size_t(len)/2);raw.seekg(0);raw.read(reinterpret_cast<char*>(table.data()),len);
    if(table.empty()||table[0]!=1)return 3;
    std::unordered_map<U,uint16_t> extra;
    std::ifstream cert(argv[3],std::ios::binary);if(!cert)return 2;
    U n=0;uint16_t rank=0;
    while(cert.read(reinterpret_cast<char*>(&n),8)){
        if(!cert.read(reinterpret_cast<char*>(&rank),2) || n%2==0 || rank<=1)return 4;
        if((n/2<table.size()&&table[n/2])||!extra.emplace(n,rank).second)return 5;
    }
    auto get=[&](U x)->U {
        if(x/2<table.size()&&table[x/2])return table[x/2];
        auto it=extra.find(x);return it==extra.end()?0:it->second;
    };
    U checked=0,biggest=0,max_v=0;
    auto correct=[&](U x,U v) {
        if(v<2 || x>(UINT64_MAX-1)/3)return false;
        auto a=get(child(3*x-1)),b=get(child(3*x+1));
        ++checked;biggest=std::max(biggest,x);max_v=std::max(max_v,v);
        if(v%2==0)return (a%2 && a<v)||(b%2 && b<v);
        return a && b && !(a%2) && !(b%2) && std::max(a,b)<v;
    };
    for(size_t i=1;i<table.size();++i)if(table[i]&&!correct(2*i+1,table[i]))return 6;
    for(auto const& item:extra)if(!correct(item.first,item.second))return 7;
    for(U i=1;i<=prefix;i+=2)if(!get(i)){std::cerr<<"Missing "<<i<<std::endl;return 8;}
    std::cout<<"{\"prefix\":"<<prefix<<",\"odd_starts_covered\":"<<(prefix+1)/2
             <<",\"checked_nonterminal_witnesses\":"<<checked<<",\"max_witnessed_position\":"<<biggest
             <<",\"maximum_move_bound\":"<<max_v-1<<"}\n";
}
