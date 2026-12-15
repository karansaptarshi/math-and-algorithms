#import <Metal/Metal.h>
#import <Foundation/Foundation.h>
#define FHERMA_LIBRARY
#include "exact.cpp"
#include <cstring>

struct Params {uint32_t n,limbs,primes,w,delta,halfsize;};
struct Prime {uint32_t p,base,shbase,scale,shscale;};
struct Twiddle { uint32_t value, quotient; };
uint32_t word_power(uint32_t x,uint32_t e,uint32_t p) {
    uint64_t y=1, b=x;
    while(e) { if(e&1) y=y*b%p; b=b*b%p; e>>=1; }
    return uint32_t(y);
}
uint32_t sh(uint32_t x,uint32_t p) {return uint32_t((uint64_t(x)<<32)/p);}

struct Tables {
    Params s{};
    std::vector<Prime> ps;
    std::vector<Twiddle> tw;
    Words basis, correction, q;
    Tables(const Ring &r) {
        Z delta=(Z(1)<<r.bits)-r.q;
        if(r.bits<96 || r.limbs>55 || delta >= (Z(1)<<32)) throw std::runtime_error("unsupported modulus");
        s.n=r.n; s.limbs=r.limbs; s.w=r.bits; s.delta=delta.get_ui();
        Z M=1, bound=256*r.n*(r.q-1)*(r.q-1);
        for(uint32_t p=(uint32_t(1)<<31)-2*r.n+1; M<=bound; p-=2*r.n) {
            if (p<=(uint32_t(1)<<30)) throw std::runtime_error("ran out of primes");
            Z zp(p);
            if (!mpz_probab_prime_p(zp.get_mpz_t(),30)) continue;
            ps.push_back({p,0,0,0,0}); M*=p;
        }
        s.primes=ps.size();
        if(s.primes>=256) throw std::runtime_error("too many CRT primes");
        basis.resize(s.primes*s.limbs); correction.resize((s.primes+1)*s.limbs);
        q.resize(s.limbs); write_words(q.data(),r.q);
        tw.resize(size_t(2)*s.n*s.primes);
        for(uint32_t j=0;j<s.primes;++j) {
            auto &pr=ps[j]; uint32_t p=pr.p,root=0;
            for(uint32_t g=2;;++g) {
                root=word_power(g,(p-1)/(2*s.n),p);
                if(word_power(root,s.n,p)==p-1) break;
            }
            pr.base=(uint64_t(1)<<32)%p; pr.shbase=sh(pr.base,p);
            Z Mi=M/p;
            write_words(basis.data()+j*s.limbs,mod(Mi,r.q));
            uint32_t m=mpz_fdiv_ui(Mi.get_mpz_t(),p);
            pr.scale=word_power(uint64_t(m)*s.n%p,p-2,p);
            pr.shscale=sh(pr.scale,p);
            uint64_t w=1;
            for(uint32_t k=0;k<2*s.n;++k) {
                tw[size_t(j)*2*s.n+k]={uint32_t(w),sh(w,p)}; w=w*root%p;
            }
        }
        for(uint32_t j=0;j<=s.primes;++j) write_words(correction.data()+j*s.limbs,mod(-M*j,r.q));
    }
};

struct Engine {
    id<MTLDevice> dev=MTLCreateSystemDefaultDevice();
    id<MTLCommandQueue> queue=[dev newCommandQueue];
    NSMutableDictionary<NSString*,id<MTLComputePipelineState>> *pipelines=[NSMutableDictionary dictionary];
    Params s;
    id<MTLBuffer> primes, roots, basis, corr, q, a, b, u, v, out;
    Engine(const Tables &t, NSString *source) : s(t.s) {
        if(!dev) throw std::runtime_error("no Metal device");
        NSError *err=nil;
        NSString *str=[NSString stringWithContentsOfFile:source encoding:NSUTF8StringEncoding error:&err];
        if(!str) throw std::runtime_error(err.localizedDescription.UTF8String);
        id<MTLLibrary> lib=[dev newLibraryWithSource:str options:nil error:&err];
        if(!lib) throw std::runtime_error(err.localizedDescription.UTF8String);
        for(NSString *name in @[@"encode",@"forward_pair",@"pointwise",@"backward",@"untwist",@"recover",@"middle"]) {
            id<MTLComputePipelineState> pipe=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:name] error:&err];
            if(!pipe) throw std::runtime_error(err.localizedDescription.UTF8String);
            [pipelines setObject:pipe forKey:name];
        }
        primes=initial(t.ps); roots=initial(t.tw); basis=initial(t.basis); corr=initial(t.correction); q=initial(t.q);
        a=allocate(size_t(s.n)*s.limbs*4); b=allocate(a.length); out=allocate(a.length);
        u=allocate(size_t(s.n)*s.primes*4); v=allocate(u.length);
    }
    id<MTLBuffer> allocate(size_t bytes) {
        id<MTLBuffer> buf=[dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
        if(!buf) throw std::runtime_error("buffer allocation failed");
        return buf;
    }
    template<typename T> id<MTLBuffer> initial(const std::vector<T> &x) {
        id<MTLBuffer> buf=allocate(x.size()*sizeof(T)); std::memcpy(buf.contents,x.data(),buf.length); return buf;
    }
    void dispatch(id<MTLCommandBuffer> cmd,NSString *name,NSArray<id<MTLBuffer>> *bufs,size_t jobs) {
        // Separate encoders establish the device-wide data dependency between FFT stages.
        id<MTLComputeCommandEncoder> enc=[cmd computeCommandEncoder];
        auto pipe=pipelines[name]; [enc setComputePipelineState:pipe];
        for(NSUInteger idx=0;idx<bufs.count;++idx) [enc setBuffer:bufs[idx] offset:0 atIndex:idx];
        [enc setBytes:&s length:sizeof(s) atIndex:bufs.count];
        [enc dispatchThreads:MTLSizeMake(jobs,1,1) threadsPerThreadgroup:MTLSizeMake(std::min<NSUInteger>(128,pipe.maxTotalThreadsPerThreadgroup),1,1)];
        [enc endEncoding];
    }
    Words run(const Words &x,const Words &y,double &gpu) {
        std::memcpy(a.contents,x.data(),a.length); std::memcpy(b.contents,y.data(),b.length);
        auto cmd=[queue commandBuffer]; size_t total=size_t(s.n)*s.primes;
        dispatch(cmd,@"encode",@[a,b,u,v,primes,roots],total);
        bool fused=s.n>=256;
        for(s.halfsize=s.n/2;s.halfsize>(fused ? 128u : 0u);s.halfsize/=2)
            dispatch(cmd,@"forward_pair",@[u,v,primes,roots],total/2);
        if(fused) dispatch(cmd,@"middle",@[u,v,primes,roots],total/2);
        else dispatch(cmd,@"pointwise",@[u,v,primes],total);
        for(s.halfsize=fused ? 256u : 1u;s.halfsize<s.n;s.halfsize*=2)
            dispatch(cmd,@"backward",@[u,primes,roots],total/2);
        dispatch(cmd,@"untwist",@[u,primes,roots],total);
        dispatch(cmd,@"recover",@[u,primes,basis,corr,q,out],s.n);
        [cmd commit]; [cmd waitUntilCompleted];
        if (cmd.status!=MTLCommandBufferStatusCompleted) throw std::runtime_error(cmd.error.localizedDescription.UTF8String);
        gpu=cmd.GPUEndTime-cmd.GPUStartTime;
        Words c(x.size()); std::memcpy(c.data(),out.contents,out.length); return c;
    }
};

int main(int argc,char **argv) {
    @autoreleasepool {
        if (argc!=5) {std::cerr<<"usage: gpu N W random_pairs rns.metal\n";return 2;}
        Ring r(std::stoul(argv[1]),std::stoul(argv[2]));
        Tables t(r);
        Engine e(t,[NSString stringWithUTF8String:argv[4]]);
        std::mt19937_64 rng(752109);
        std::cout<<"Metal device="<<e.dev.name.UTF8String<<" N="<<r.n<<" W="<<r.bits<<" RNS primes="<<t.s.primes<<std::endl;
        unsigned cases=std::stoul(argv[3]);
        double batch_gpu=0;
        for(unsigned j=0;j<cases+2;++j) { @autoreleasepool {
            Words x(r.n*r.limbs),y(x.size());
            if(j==0) {
                for(size_t k=0;k<r.n;++k) {
                    write_words(x.data()+k*r.limbs,r.q-1);
                    write_words(y.data()+k*r.limbs,r.q-1);
                }
            } else if(j==1) {
                write_words(x.data()+(r.n-1)*r.limbs,r.q-1);
                write_words(y.data()+r.limbs,r.q-1);
            } else { x=r.sample(rng); y=r.sample(rng); }
            double gpu=0; Words actual=e.run(x,y,gpu);
            auto expected=r.multiply(x,y);
            if(actual!=expected) {
                auto off=std::mismatch(actual.begin(),actual.end(),expected.begin()).first-actual.begin();
                size_t k=off/r.limbs;
                std::cerr<<"mismatch case="<<j<<" coeff="<<k<<" actual="<<read_words(actual.data()+k*r.limbs,r.limbs)<<" expected="<<read_words(expected.data()+k*r.limbs,r.limbs)<<std::endl;
                return 1;
            }
            if(j>=2) batch_gpu+=gpu;
            std::cout<<"case="<<j<<" all_coefficients_match GPU_seconds="<<gpu<<std::endl;
        }}
        std::cout<<"PASS random_pairs="<<cases<<" random_coefficients_compared="<<size_t(cases)*r.n<<" cumulative_random_GPU_seconds="<<batch_gpu<<std::endl;
    }
}
