// Exact finite-domain winning strategies in Althöfer's alternating 3n±1 game.
// All exits from the bounded graph stay unknown. Resolved states are unconditional.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using U=uint32_t;
using L=uint64_t;
static U odd_part(L x) { return static_cast<U>(x >> __builtin_ctzll(x)); }
int main(int argc,char **argv) {
    const U top=argc>1?std::stoul(argv[1]):20000001;
    const U count=(top+1)/2;
    const std::string prefix=argc>2?argv[2]:"game";
    // rank+1, zero means undetermined. Its low bit determines the winner.
    // Even distance = losing, odd distance = winning.
    std::vector<uint16_t> rank(count,0);
    std::vector<uint8_t> winning_children(count,0);
    std::vector<U> frontier{1};rank[0]=1;
    L solved=1,win=0,lose=1;
    std::ofstream log(prefix+"-layers.tsv");log<<"distance\tnewly_resolved\ttotal_resolved\n";
    for(U dist=0;!frontier.empty();++dist){
        if(dist+3>=std::numeric_limits<uint16_t>::max())return 7;
        log<<dist<<"\t"<<frontier.size()<<"\t"<<solved<<"\n";
        std::vector<U> next;
        for(U child:frontier) {
            if(child%3==0)continue;
            for(L x=2ULL*child;x<=3ULL*top+1;x*=2) {
                // Exactly one of x±1 is divisible by three.
                U n=static_cast<U>((x+(x%3==2?1:-1))/3);
                if(n<=1 || n>top)continue;
                U i=n/2;
                if(rank[i])continue;
                if(dist%2==0 || ++winning_children[i]==2) {
                    rank[i]=dist+2;
                    next.push_back(n);++solved;
                    if(dist%2==0)++win;else ++lose;
                }
            }
        }
        frontier=std::move(next);
    }
    U first_unknown=0,max_rank=0;L edge_checks=0;
    for(U i=1;i<count;++i) {
        U n=2*i+1;
        if(!rank[i]){if(!first_unknown)first_unknown=n;continue;}
        U a=odd_part(3ULL*n-1),b=odd_part(3ULL*n+1);
        auto get=[&](U c)->U{return c<=top?rank[c/2]:0;};
        U ra=get(a),rb=get(b),v=rank[i];max_rank=std::max(max_rank,v-1);
        if(v%2==0) {
            if((ra!=v-1 && rb!=v-1) || (ra%2==1 && ra<v-1) || (rb%2==1 && rb<v-1))return 3;
        } else if(ra==0 || rb==0 || ra%2 || rb%2 || std::max(ra,rb)!=v-1)return 4;
        edge_checks+=2;
    }
    std::ofstream output(prefix+"-ranks.u16",std::ios::binary);
    output.write(reinterpret_cast<const char*>(rank.data()),rank.size()*sizeof(uint16_t));output.close();
    std::cout<<"{\"maximum_n\":"<<top<<",\"resolved\":"<<solved<<",\"winning\":"<<win
             <<",\"losing_including_terminal\":"<<lose<<",\"first_unresolved\":"<<first_unknown
             <<",\"maximum_certified_distance\":"<<max_rank<<",\"checked_forward_edges\":"<<edge_checks<<"}\n";
}
