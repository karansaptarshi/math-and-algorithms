#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

struct Point { double x, y, angle; };
struct Block { double x, y, width, height; };
struct Interval { double lo, hi; };
struct Setup { int k, tick, width, height, slope, phase; };
constexpr int ticks = 96;
constexpr int phases = 12;
const std::vector<double> angles = {45, 43, 40, 36.86989764584402, 35, 33.69006752598, 31, 28.07248693585, 26.56505117708, 24, 22.61986494804, 20, 18.43494882292, 16.26020470831, 14.2500326978, 12.68038349, 11.42118627, 9.52728338, 7.62814966, 5.72481045, 3.81830487};
constexpr double epsilon = 2e-11;

int packGeometry(double side, int width, int height, double angle, double phase, std::vector<Point>* output = nullptr) {
    double c = std::cos(angle), d = std::sin(angle);
    double half = (c+d)/2, edge = side/2-half;
    if (edge < 0) return 0;
    double w=width, h=height, l=side/2;
    std::array<Block,4> blocks = {{{-l+w/2,-l+h/2,w,h},{l-h/2,-l+w/2,h,w},
                                    {l-w/2,l-h/2,w,h},{-l+h/2,l-w/2,h,w}}};
    if (output) for (auto b : blocks)
        for (int i=0; i<b.width; ++i) for (int j=0; j<b.height; ++j)
            output->push_back({b.x-b.width/2+i+0.5,b.y-b.height/2+j+0.5,0});
    int count=4*width*height;
    double maxv=edge*(c+d);
    for (int row=std::ceil(-maxv-phase-epsilon);row<=std::floor(maxv-phase+epsilon);++row) {
        const double v=row+phase;
        const double begin=std::max((-edge+v*d)/c,(-edge-v*c)/d);
        const double end=std::min((edge+v*d)/c,(edge-v*c)/d);
        if (begin>end+epsilon) continue;
        std::array<Interval,4> banned;
        int n=0;
        for (auto b:blocks) {
            double bu=c*b.x+d*b.y, bv=-d*b.x+c*b.y;
            if (std::abs(v-bv) >= (d*b.width+c*b.height+1)/2-epsilon) continue;
            double rx=b.width/2+half, ry=b.height/2+half, ru=(b.width*c+b.height*d+1)/2;
            double lo=std::max({(b.x-rx+v*d)/c,(b.y-ry-v*c)/d,bu-ru});
            double hi=std::min({(b.x+rx+v*d)/c,(b.y+ry-v*c)/d,bu+ru});
            if (hi>lo+epsilon && hi>begin && lo<end) banned[n++]={lo,hi};
        }
        std::sort(banned.begin(),banned.begin()+n,[](auto a,auto b){return a.lo<b.lo;});
        double next=begin;
        auto fill=[&](double limit){
            const int m=std::max(0,1+int(std::floor(limit-next+epsilon)));
            if (output) for (int i=0;i<m;++i) output->push_back({(next+i)*c-v*d,(next+i)*d+v*c,angle});
            count+=m; next+=m;
        };
        for(int i=0;i<n;++i) {fill(std::min(end,banned[i].lo));next=std::max(next,banned[i].hi);}
        fill(end);
    }
    return count;
}
int pack(Setup s, std::vector<Point>* pts=nullptr) {
    return packGeometry(s.k + s.tick/double(ticks), s.width, s.height, angles.at(s.slope)*std::acos(-1.)/180., s.phase/double(phases), pts);
}

int main(int argc,char**argv) {
    if (argc>1 && std::string(argv[1])=="coordinates"){
        int n,w,h; double side,angle,phase; std::cout<<std::setprecision(17);
        while(std::cin>>n>>side>>w>>h>>angle>>phase){
            std::vector<Point> pts; int count=packGeometry(side,w,h,angle,phase,&pts);
            if(count<n || int(pts.size())!=count) return 2;
            for(int i=0;i<n;++i) std::cout<<pts[i].x<<" "<<pts[i].y<<" "<<pts[i].angle<<"\n";
        }
        return 0;
    }
    if(argc>1 && std::string(argv[1])=="refine"){
        std::mt19937 rng(1799);
        std::uniform_real_distribution<double> unit(0,1);
        int n; Setup s; std::cout<<std::setprecision(17);
        while(std::cin>>n>>s.k>>s.tick>>s.width>>s.height>>s.slope>>s.phase){
            double best=s.k+s.tick/double(ticks);
            double theta=angles.at(s.slope)*std::acos(-1.)/180., v=s.phase/double(phases);
            int w=s.width,h=s.height;
            for(int sample=0;sample<3000;++sample){
                int cw=w,ch=h; double ca=theta,cv=v;
                if(sample%13==0){
                    int sum=std::max(2,s.k-int(unit(rng)*4));
                    ch=1+int(unit(rng)*(sum/2));cw=sum-ch;
                    ca=(3+42*unit(rng))*std::acos(-1.)/180.;cv=unit(rng)*.5;
                } else if(sample>0) {
                    double scale=std::pow(10.,-int(unit(rng)*5));
                    ca=std::clamp(theta+scale*(unit(rng)-.5)*.5,0.001,std::acos(-1.)*.25);
                    cv=std::clamp(v+scale*(unit(rng)-.5),0.,.5);
                }
                double lo=std::max(std::sqrt(double(n)),double(s.k));
                double hi=best-2e-10;
                if(packGeometry(hi,cw,ch,ca,cv)<n) continue;
                for(int j=0;j<28;++j){
                    double mid=.5*(lo+hi);
                    if(packGeometry(mid,cw,ch,ca,cv)>=n) hi=mid; else lo=mid;
                }
                best=hi;theta=ca;v=cv;w=cw;h=ch;
            }
            std::cout<<n<<" "<<best<<" "<<w<<" "<<h<<" "<<theta<<" "<<v<<"\n";
        }
        return 0;
    }
    if (argc>1 && std::string(argv[1])=="render") {
        Setup s;
        std::cout<<std::setprecision(17);
        while(std::cin>>s.k>>s.tick>>s.width>>s.height>>s.slope>>s.phase){
            std::vector<Point> pts;int count=pack(s,&pts);
            std::cout<<count<<"\n";
            for(auto p:pts)std::cout<<p.x<<" "<<p.y<<" "<<p.angle<<"\n";
        }
        return 0;
    }
    int start=std::stoi(argv[1]),stop=std::stoi(argv[2]),stride=std::stoi(argv[3]);
    for(int k=start;k<=stop;++k){
        std::vector<int> best((k+1)*(k+1)+1,96);std::vector<Setup> witnesses(best.size());
        for(int tick=stride;tick<ticks;tick+=stride)
        for(int missing=0;missing<std::min(k-1,4);++missing)
        for(int h=1;2*h<=k-missing;++h)
        for(size_t a=0;a<angles.size();++a)
        for(int phase=0;phase<=phases/2;++phase){
            Setup s{k,tick,k-missing-h,h,int(a),phase};int count=pack(s);
            for(int n=k*k+1;n<=count && n<=1000;++n) if(tick<best.at(n)){best[n]=tick;witnesses[n]=s;}
        }
        for(int n=k*k+1;n<int(best.size()) && n<=1000;++n)if(best[n]<96){
            auto s=witnesses[n];std::cout<<n<<" "<<s.k<<" "<<s.tick<<" "<<s.width<<" "<<s.height<<" "<<s.slope<<" "<<s.phase<<"\n";
        }
        std::cout.flush();
    }
}
