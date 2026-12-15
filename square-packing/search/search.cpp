#include <algorithm>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <vector>

struct Witness {
    double side = 1001;
    int k = 0, side_tick = 0, numerator = 0, denominator = 1;
    int phase = 0, lo = 0, hi = 0;
};
constexpr int side_steps = 96;
constexpr int phases = 48;

// A packing consists of two opposite grid corners and integer-width tilted lanes.
// Prefix sums let every pair of lane boundaries compete in one sweep.
int main(int argc, char** argv) {
    int tmax = argc > 1 ? std::stoi(argv[1]) : 16;
    std::vector<Witness> best(1001);
    for (int n=1; n<=1000; ++n) {
        int k = int(std::ceil(std::sqrt(n)));
        best[n] = {double(k), k};
    }
    for (int k=1; k<=31; ++k) {
        const int after = std::min(1000,(k+1)*(k+1));
        std::vector<Witness> counts(after+1);
        for (int q=2; q<=tmax; ++q) for (int p=1; p<q; ++p) {
            if (std::gcd(p,q)!=1 || p*p+2*p*q>q*q) continue;
            const double c = double(q*q-p*p)/(q*q+p*p);
            const double s = double(2*p*q)/(q*q+p*p);
            std::vector<double> levels;
            for (int i=1; i<=k; ++i) for (int j=1; j<=k; ++j)
                levels.push_back(c*i+s*j);
            std::sort(levels.begin(),levels.end());
            for (int st=1; st<side_steps; ++st) {
                double L=k+double(st)/side_steps;
                const double T=L*(c+s), h=(c+s)/2, inner=L-2*h;
                if (inner<0) continue;
                for (int phase=0; phase<phases; ++phase) {
                    double f=double(phase)/phases;
                    int prefix=0, best_left=0, ai=0, cur=0, blo=0, bhi=0;
                    auto left=levels.begin();
                    auto right=levels.end();
                    for (int j=-1; j<=std::ceil(T-f)+1; ++j) {
                        double v=j+f;
                        while (left!=levels.end() && *left <= v+1e-11) ++left;
                        while (right!=levels.begin() && *(right-1)>T-v+1e-11) --right;
                        int proposal=int(left-levels.begin())-prefix;
                        if (j==-1 || proposal>best_left) {best_left=proposal; ai=j;}
                        int total=best_left+prefix+int(right-levels.begin());
                        if (total>cur) {cur=total; blo=ai; bhi=j;}
                        const double offset=v+.5-h*(c+s);
                        const double cap=inner*(c+s);
                        if (offset >= -1e-11 && offset<=cap+1e-11) {
                            double span=std::min(inner/c,std::min(offset,cap-offset)/(c*s));
                            prefix+=std::max(0,1+int(std::floor(span+1e-10)));
                        }
                    }
                    if (cur>k*k && L<counts[std::min(cur,after)].side)
                        counts[std::min(cur,after)]={L,k,st,p,q,phase,blo,bhi};
                }
            }
        }
        for (int n=after; n>k*k; --n) {
            if (n<after && counts[n+1].side<counts[n].side) counts[n]=counts[n+1];
            if (counts[n].side<best[n].side) best[n]=counts[n];
        }
        std::cerr<<"completed floor side "<<k<<"\n";
    }
    std::cout<<std::setprecision(15);
    for (int n=1;n<=1000;++n) {
        auto a=best[n];
        std::cout<<n<<' '<<a.k<<' '<<a.side_tick<<' '<<a.numerator<<' '<<a.denominator
                 <<' '<<a.phase<<' '<<a.lo<<' '<<a.hi<<'\n';
    }
}
