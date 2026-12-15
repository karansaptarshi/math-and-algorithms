#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using Words = std::vector<uint32_t>;
using Clock = std::chrono::steady_clock;
double seconds(Clock::time_point start) {
    return std::chrono::duration<double>(Clock::now() - start).count();
}

Z read_words(const uint32_t *src, size_t n) {
    Z z;
    mpz_import(z.get_mpz_t(), n, -1, 4, 0, 0, src);
    return z;
}
// The destination slot must start zeroed.
void write_words(uint32_t *dst, const Z &z) {
    mpz_export(dst, nullptr, -1, 4, 0, 0, z.get_mpz_t());
}
Z mod(Z x, const Z &q) {
    mpz_mod(x.get_mpz_t(), x.get_mpz_t(), q.get_mpz_t());
    return x;
}
Z power(const Z &x, const Z &e, const Z &q) {
    Z r;
    mpz_powm(r.get_mpz_t(), x.get_mpz_t(), e.get_mpz_t(), q.get_mpz_t());
    return r;
}
unsigned log2_exact(size_t n) {
    unsigned v = 0;
    while ((size_t(1) << v) < n) ++v;
    if ((size_t(1) << v) != n || n < 2) throw std::runtime_error("N must be a power of two");
    return v;
}

struct Ring {
    size_t n, limbs, chunk;
    unsigned bits;
    Z q;
    Ring(size_t n_, unsigned w) : n(n_), limbs((w+31)/32),
        chunk((2*w+log2_exact(n)+31)/32), bits(w), q((Z(1)<<w)-2*n+1) {
        while (q > 2 && !mpz_probab_prime_p(q.get_mpz_t(), 40)) q -= 2*n;
        if (q <= 2) throw std::runtime_error("no prime");
        if (n*(q-1)*(q-1) >= (Z(1) << (32*chunk))) throw std::runtime_error("packing bound");
    }
    Words sample(std::mt19937_64 &rng) const {
        Words out(n*limbs);
        for (size_t i=0; i<n; ++i) {
            uint32_t *p = &out[i*limbs];
            do {
                for (size_t k=0; k<limbs; k+=2) {
                    uint64_t r = rng();
                    p[k] = uint32_t(r);
                    if (k+1<limbs) p[k+1] = uint32_t(r>>32);
                }
                if (bits % 32) p[limbs-1] &= (uint32_t(1) << (bits%32))-1;
            } while (read_words(p, limbs) >= q);
        }
        return out;
    }
    Z pack(const Words &a) const {
        Words padded(n*chunk, 0);
        for (size_t i=0; i<n; ++i)
            std::copy_n(a.data()+i*limbs, limbs, padded.data()+i*chunk);
        return read_words(padded.data(), padded.size());
    }
    Words multiply(const Words &a, const Words &b) const {
        Z x = pack(a), y = pack(b);
        Z product = x*y;
        Words bins(2*n*chunk, 0), out(n*limbs, 0);
        write_words(bins.data(), product);
        for (size_t i=0; i<n; ++i) {
            Z low = read_words(&bins[i*chunk], chunk);
            Z high = read_words(&bins[(i+n)*chunk], chunk);
            write_words(&out[i*limbs], mod(low-high, q));
        }
        return out;
    }
};

// This verification path uses finite-field transforms and never packs integer digits.
struct Transform {
    const Ring &r;
    std::vector<Z> twist, untwist, omega, inverse;
    Z root, scale;
    Transform(const Ring &ring) : r(ring), twist(r.n), untwist(r.n), omega(r.n/2), inverse(r.n/2) {
        for (unsigned base=2;; ++base) {
            root = power(Z(base), (r.q-1)/(2*r.n), r.q);
            if (power(root,Z(r.n),r.q) == r.q-1) break;
        }
        Z invroot = power(root, r.q-2, r.q);
        fill(twist, root); fill(untwist, invroot);
        fill(omega, mod(root*root,r.q)); fill(inverse, mod(invroot*invroot,r.q));
        scale = power(Z(r.n),r.q-2,r.q);
    }
    void fill(std::vector<Z> &table, const Z &w) {
        table[0] = 1;
        for (size_t i=1;i<table.size();++i) table[i] = mod(table[i-1]*w,r.q);
    }
    void fft(std::vector<Z> &x, const std::vector<Z> &powers) const {
        for (size_t i=1,j=0; i<r.n;++i) {
            size_t bit=r.n/2;
            while (j&bit) { j ^= bit; bit >>= 1; }
            j ^= bit;
            if (i<j) std::swap(x[i],x[j]);
        }
        for (size_t width=2;width<=r.n;width*=2) {
            size_t half=width/2, step=r.n/width;
            for (size_t i=0;i<r.n;i+=width)
                for (size_t j=0;j<half;++j) {
                    Z v = mod(x[i+j+half]*powers[j*step],r.q);
                    Z t = x[i+j]-v;
                    if (t<0) t+=r.q;
                    x[i+j]+=v;
                    if (x[i+j]>=r.q) x[i+j]-=r.q;
                    x[i+j+half].swap(t);
                }
        }
    }
    std::vector<Z> forward(const Words &a) const {
        std::vector<Z> x(r.n);
        for (size_t i=0;i<r.n;++i) x[i] = mod(read_words(&a[i*r.limbs],r.limbs)*twist[i],r.q);
        fft(x,omega);
        return x;
    }
    void compare(const Words &a, const Words &b, const Words &expected) const {
        auto x=forward(a), y=forward(b);
        for (size_t i=0;i<r.n;++i) x[i] = mod(x[i]*y[i],r.q);
        fft(x,inverse);
        for (size_t i=0;i<r.n;++i) {
            Z c=mod(x[i]*mod(untwist[i]*scale,r.q),r.q);
            if (c!=read_words(&expected[i*r.limbs],r.limbs))
                throw std::runtime_error("transform disagrees at " + std::to_string(i));
        }
    }
};

Z direct(const Ring &r,const Words &a,const Words &b,size_t k) {
    Z sum=0;
    for (size_t i=0;i<r.n;++i) {
        Z x=read_words(&a[i*r.limbs],r.limbs);
        Z y=read_words(&b[((r.n+k-i)%r.n)*r.limbs],r.limbs);
        if (i<=k) mpz_addmul(sum.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
        else mpz_submul(sum.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
    }
    return mod(sum,r.q);
}

void edges() {
    std::mt19937_64 rng(20261123);
    for (unsigned w : {17u,32u,65u,127u}) {
        Ring r(16,w);
        Transform tr(r);
        for (int pattern=0;pattern<5;++pattern) {
            Words a(r.n*r.limbs),b(a.size());
            if (pattern==1) {
                write_words(&a[(r.n-1)*r.limbs],r.q-1); write_words(&b[r.limbs],1);
            } else if (pattern==2 || pattern==3) {
                for (size_t i=0;i<r.n;++i) {
                    write_words(&a[i*r.limbs],r.q-1);
                    write_words(&b[i*r.limbs],pattern==2 || i%2 ? r.q-1 : Z(0));
                }
            } else if (pattern==4) {a=r.sample(rng); b=r.sample(rng);}
            auto c=r.multiply(a,b);
            tr.compare(a,b,c);
            for (size_t j=0;j<r.n;++j)
                if (direct(r,a,b,j)!=read_words(&c[j*r.limbs],r.limbs)) throw std::runtime_error("edge case");
        }
    }
    std::cout<<"20 edge cases passed direct and transform comparisons\n";
}

#ifndef FHERMA_LIBRARY
int main(int argc,char **argv) {
    if (argc==1) { edges(); return 0; }
    if (argc!=5) {std::cerr<<"usage: exact N W pairs seed\n";return 2;}
    size_t n=std::stoull(argv[1]); unsigned w=std::stoul(argv[2]);
    unsigned count=std::stoul(argv[3]); uint64_t seed=std::stoull(argv[4]);
    Ring r(n,w); Transform tr(r);
    std::cout << "N="<<n<<" W="<<w<<" pairs="<<count<<" seed="<<seed<<" delta="<<((Z(1)<<w)-r.q)<<std::endl;
    std::mt19937_64 rng(seed);
    double total=0; size_t direct_checks=0, ntt_checks=0;
    for (unsigned pair=0;pair<count;++pair) {
        Words a=r.sample(rng), b=r.sample(rng);
        auto start=Clock::now(); Words c=r.multiply(a,b); total+=seconds(start);
        if (pair==0 || pair+1==count) {
            tr.compare(a,b,c); ++ntt_checks;
        }
        // Independently recompute two coefficients with exact signed dot products.
        for (unsigned j=0;j<2;++j) {
            size_t k=(j==0 ? pair : n/2 + 977*pair) % n;
            if (direct(r,a,b,k)!=read_words(&c[k*r.limbs],r.limbs))
                throw std::runtime_error("direct coefficient check at pair "+std::to_string(pair));
            ++direct_checks;
        }
        if (pair==0 || (pair+1)%16==0 || pair+1==count)
            std::cout<<"completed="<<pair+1<<" cumulative_product_seconds="<<total<<std::endl;
    }
    std::cout << "PASS full_transform_products="<<ntt_checks<<" checked_direct_coefficients="<<direct_checks<<" total_output_coefficients="<<count*n<<std::endl;
}
#endif
