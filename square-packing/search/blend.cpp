#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <queue>
#include <string>
#include <vector>
using I = std::int64_t;
struct Point { I x,y; };
struct Config { int k,st,p,q,ring,ax,ay; };
struct Result { int score; std::vector<Point> flat, tilt; I scale,C,S,D; };
constexpr int resolution=96;

Result pack(Config a, bool keep=false) {
    const I k=a.k, D=a.q*a.q+a.p*a.p, C=a.q*a.q-a.p*a.p, S=2*a.p*a.q;
    const I scale=8*resolution*D, side=(resolution*k+a.st)*(scale/resolution);
    const I mid=side/2, h=scale*(C+S)/(2*D);
    std::vector<Point> left,right;
    for(int y=0;y<a.ring;++y) for(int x=0;x<k-a.ring;++x){
        Point u{scale*x+scale/2,scale*y+scale/2};
        for(int t=0;t<4;++t) {left.push_back(u);u={side-u.y,u.x};}
    }
    for(int y=0;y<k-2*a.ring;++y) for(int x=0;x<k-2*a.ring;++x)
        left.push_back({mid+(2*x+1-k+2*a.ring)*scale/2,
                        mid+(2*y+1-k+2*a.ring)*scale/2});
    const int e=int(k)+3, width=2*e+1;
    std::vector<int> index(width*width,-1);
    for(int j=-e;j<=e;++j) for(int i=-e;i<=e;++i) {
        I u=(4*i+a.ax),v=(4*j+a.ay);
        Point r{mid+(C*u-S*v)*(scale/(4*D)),mid+(S*u+C*v)*(scale/(4*D))};
        if(r.x<h || r.y<h || r.x>side-h || r.y>side-h) continue;
        index[(j+e)*width+i+e]=int(right.size()); right.push_back(r);
    }
    // Each lattice is internally disjoint. The only conflicts are between
    // lattices; a maximum independent set follows from bipartite matching.
    std::vector<std::vector<int>> adj(left.size());
    const I lim=(scale/2+h);
    for(size_t l=0;l<left.size();++l){
        I x=left[l].x-mid,y=left[l].y-mid;
        int i0=int(std::floor(double(C*x+S*y)/(D*scale)-a.ax/4.0));
        int j0=int(std::floor(double(C*y-S*x)/(D*scale)-a.ay/4.0));
        for(int j=std::max(-e,j0-1);j<=std::min(e,j0+2);++j)
        for(int i=std::max(-e,i0-1);i<=std::min(e,i0+2);++i){
            int r=index[(j+e)*width+i+e]; if(r<0)continue;
            I dx=left[l].x-right[r].x,dy=left[l].y-right[r].y;
            if(std::abs(dx)<lim && std::abs(dy)<lim &&
               std::abs(C*dx+S*dy)<lim*D && std::abs(C*dy-S*dx)<lim*D)
                adj[l].push_back(r);
        }
    }
    std::vector<int> ml(left.size(),-1),mr(right.size(),-1),level(left.size());
    auto layers=[&](){
        std::queue<int> todo; bool exposed=false;
        std::fill(level.begin(),level.end(),-1);
        for(int i=0;i<int(left.size());++i) if(ml[i]==-1){level[i]=0;todo.push(i);}
        while(!todo.empty()){
            int l=todo.front();todo.pop();
            for(int r:adj[l]) if(ml[l]!=r){
                int m=mr[r]; if(m<0)exposed=true;
                else if(level[m]<0){level[m]=level[l]+1;todo.push(m);}
            }
        }
        return exposed;
    };
    std::function<bool(int)> augment=[&](int l){
        for(int r:adj[l]){
            int m=mr[r]; if(m<0 || (level[m]==level[l]+1 && augment(m))){
                ml[l]=r;mr[r]=l;return true;
            }
        }
        level[l]=-1;return false;
    };
    int matches=0;
    while(layers()) for(int i=0;i<int(left.size());++i)
        if(ml[i]<0 && augment(i)) ++matches;
    Result result{int(left.size()+right.size())-matches,{},{},scale,C,S,D};
    if(keep){
        for(int i=0;i<int(left.size());++i) if(level[i]>=0)result.flat.push_back(left[i]);
        for(int r=0;r<int(right.size());++r)
            if(mr[r]<0 || level[mr[r]]<0)result.tilt.push_back(right[r]);
        if(result.flat.size()+result.tilt.size()!=size_t(result.score)) std::abort();
    }
    return result;
}
int main(int argc,char** argv) {
    if(argc>1 && std::string(argv[1])=="render"){
        Config a;
        while(std::cin>>a.k>>a.st>>a.p>>a.q>>a.ring>>a.ax>>a.ay){
            auto b=pack(a,true);
            std::cout<<b.score<<" "<<b.scale<<" "<<b.C<<" "<<b.S<<" "<<b.D<<"\n";
            for(auto u:b.flat)std::cout<<u.x<<" "<<u.y<<" 0\n";
            for(auto u:b.tilt)std::cout<<u.x<<" "<<u.y<<" 1\n";
        }return 0;
    }
    int k0=argc>1?std::stoi(argv[1]):1,k1=argc>2?std::stoi(argv[2]):31;
    std::vector<std::array<int,2>> tilts={{1,16},{1,12},{1,9},{1,7},{1,5},{1,4},{1,3},{2,5},{5,12},{12,29},{29,70}};
    for(int k=k0;k<=k1;++k){
        std::vector<int> bestlen(2*k+2,96);
        std::vector<Config> best(bestlen.size());
        for(int st=8;st<96;st+=4)for(auto tilt:tilts)
        for(int ring:{k/2,std::max(1,k/4),0}){
            if(2*ring>k)continue;
            for(auto phase:std::array<std::array<int,2>,4>{{{0,0},{2,2},{0,2},{1,1}}}){
                Config a{k,st,tilt[0],tilt[1],ring,phase[0],phase[1]};
                int count=pack(a).score;
                for(int dn=1;dn<=std::min(int(bestlen.size())-1,count-k*k);++dn)
                    if(st<bestlen[dn]){bestlen[dn]=st;best[dn]=a;}
            }
        }
        for(int dn=1;dn<int(bestlen.size());++dn) if(bestlen[dn]<96 && k*k+dn<=1000){
            auto a=best[dn];std::cout<<k*k+dn<<" "<<k<<" "<<a.st<<" "<<a.p<<" "<<a.q<<" "<<a.ring<<" "<<a.ax<<" "<<a.ay<<"\n";
        }
        std::cout.flush();std::cerr<<"finished "<<k<<"\n";
    }
}
