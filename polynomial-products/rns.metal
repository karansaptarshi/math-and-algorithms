#include <metal_stdlib>
using namespace metal;

struct Params { uint n, limbs, primes, w, delta, halfsize; };
struct Prime { uint p, base, shbase, scale, shscale; };
uint plusmod(uint a, uint b, uint p) { uint t=a+b; return t>=p ? t-p : t; }
uint minusmod(uint a, uint b, uint p) { return a>=b ? a-b : a+(p-b); }
uint shoup(uint a, uint b, uint sh, uint p) {
    uint v = a*b - mulhi(a,sh)*p;
    return v>=p ? v-p : v;
}
uint wordmod(uint a,uint p) {
    // All selected primes exceed 2^30, so a < 4p.
    if (a>=2*p) a-=2*p;
    return a>=p ? a-p : a;
}
kernel void encode(device const uint *a [[buffer(0)]],device const uint *b [[buffer(1)]],
    device uint *u [[buffer(2)]],device uint *v [[buffer(3)]],
    device const Prime *ps [[buffer(4)]],device const uint2 *t [[buffer(5)]],
    constant Params &s [[buffer(6)]],uint id [[thread_position_in_grid]]) {
    uint i=id%s.n,j=id/s.n;
    Prime pr=ps[j]; uint x=0,y=0;
    for(uint k=s.limbs;k>0;--k) {
        uint off=i*s.limbs+k-1;
        x=plusmod(shoup(x,pr.base,pr.shbase,pr.p),wordmod(a[off],pr.p),pr.p);
        y=plusmod(shoup(y,pr.base,pr.shbase,pr.p),wordmod(b[off],pr.p),pr.p);
    }
    uint2 f=t[2*s.n*j+i];
    u[id]=shoup(x,f.x,f.y,pr.p); v[id]=shoup(y,f.x,f.y,pr.p);
}
kernel void forward_pair(device uint *u [[buffer(0)]],device uint *v [[buffer(1)]],
    device const Prime *ps [[buffer(2)]],device const uint2 *t [[buffer(3)]],
    constant Params &s [[buffer(4)]],uint id [[thread_position_in_grid]]) {
    uint j=id/(s.n/2), i=id%(s.n/2), k=i%s.halfsize;
    uint lo=j*s.n+2*(i-k)+k,hi=lo+s.halfsize,p=ps[j].p;
    uint2 w=t[2*s.n*j+k*(s.n/s.halfsize)];
    uint a=u[lo],b=u[hi],c=v[lo],d=v[hi];
    u[lo]=plusmod(a,b,p); u[hi]=shoup(minusmod(a,b,p),w.x,w.y,p);
    v[lo]=plusmod(c,d,p); v[hi]=shoup(minusmod(c,d,p),w.x,w.y,p);
}
kernel void pointwise(device uint *u [[buffer(0)]],device const uint *v [[buffer(1)]],
    device const Prime *ps [[buffer(2)]],constant Params &s [[buffer(3)]],
    uint id [[thread_position_in_grid]]) {
    u[id]=uint((ulong(u[id])*v[id])%ps[id/s.n].p);
}
kernel void backward(device uint *u [[buffer(0)]],device const Prime *ps [[buffer(1)]],
    device const uint2 *t [[buffer(2)]],constant Params &s [[buffer(3)]],
    uint id [[thread_position_in_grid]]) {
    uint j=id/(s.n/2),i=id%(s.n/2),k=i%s.halfsize;
    uint lo=j*s.n+2*(i-k)+k,hi=lo+s.halfsize,p=ps[j].p;
    uint2 w=t[2*s.n*j+((-k*(s.n/s.halfsize))&(2*s.n-1))];
    uint a=u[lo],b=shoup(u[hi],w.x,w.y,p);
    u[lo]=plusmod(a,b,p); u[hi]=minusmod(a,b,p);
}
kernel void untwist(device uint *u [[buffer(0)]],device const Prime *ps [[buffer(1)]],
    device const uint2 *t [[buffer(2)]],constant Params &s [[buffer(3)]],
    uint id [[thread_position_in_grid]]) {
    uint i=id%s.n,j=id/s.n; Prime pr=ps[j];
    uint2 w=t[2*s.n*j+((-i)&(2*s.n-1))];
    u[id]=shoup(shoup(u[id],w.x,w.y,pr.p),pr.scale,pr.shscale,pr.p);
}
kernel void recover(device const uint *u [[buffer(0)]],device const Prime *ps [[buffer(1)]],
    device const uint *basis [[buffer(2)]],device const uint *correction [[buffer(3)]],
    device const uint *q [[buffer(4)]],device uint *out [[buffer(5)]],
    constant Params &s [[buffer(6)]],uint i [[thread_position_in_grid]]) {
    // The host guarantees limbs <= 55, W >= 96, primes < 256, and a 32-bit delta.
    ulong lo[55],hi[55];
    for (uint k=0;k<s.limbs;++k) { lo[k]=0; hi[k]=0; }
    uint fraction=0;
    for (uint j=0;j<s.primes;++j) {
        uint a=u[j*s.n+i];
        fraction+=uint((ulong(a)<<16)/ps[j].p);
        for (uint k=0;k<s.limbs;++k) {
            ulong z=ulong(a)*basis[j*s.limbs+k];
            lo[k]+=uint(z); hi[k]+=z>>32;
        }
    }
    uint adjust=(fraction+32768u)>>16;
    uint z[58]; ulong carry=0;
    for(uint k=0;k<s.limbs;++k) {
        ulong sum=lo[k]+carry+correction[adjust*s.limbs+k];
        z[k]=uint(sum); carry=hi[k]+(sum>>32);
    }
    z[s.limbs]=uint(carry); z[s.limbs+1]=uint(carry>>32);
    uint whole=s.w/32, offset=s.w%32;
    for (;;) {
        ulong h=ulong(z[whole])|(ulong(z[whole+1])<<32);
        if (offset) {
            h=(h>>offset)|(ulong(z[whole+2])<<(64-offset));
            z[whole]&=(1u<<offset)-1; z[whole+2]=0;
        } else z[whole]=0;
        z[whole+1]=0;
        if (!h) break;
        ulong v=ulong(uint(h))*s.delta+z[0];
        z[0]=uint(v);
        v=ulong(uint(h>>32))*s.delta+z[1]+(v>>32);
        z[1]=uint(v);
        carry=v>>32;
        for(uint k=2;carry && k<=s.limbs+1;++k) {
            v=ulong(z[k])+carry; z[k]=uint(v); carry=v>>32;
        }
    }
    bool ge=true;
    for(uint k=s.limbs;k>0;--k) {
        if(z[k-1]!=q[k-1]) {ge=z[k-1]>q[k-1];break;}
    }
    uint borrow=0;
    for(uint k=0;k<s.limbs;++k) {
        uint v=z[k];
        if (ge) { ulong sub=ulong(q[k])+borrow; borrow=ulong(v)<sub; v-=uint(sub); }
        out[i*s.limbs+k]=v;
    }
}
kernel void middle(device uint *u [[buffer(0)]],device const uint *v [[buffer(1)]],
    device const Prime *ps [[buffer(2)]],device const uint2 *t [[buffer(3)]],
    constant Params &s [[buffer(4)]],uint lane [[thread_index_in_threadgroup]],
    uint3 group [[threadgroup_position_in_grid]]) {
    threadgroup uint a[256],b[256];
    uint base=group.x*256,j=base/s.n,p=ps[j].p;
    a[lane]=u[base+lane]; a[lane+128]=u[base+128+lane];
    b[lane]=v[base+lane]; b[lane+128]=v[base+128+lane];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for(uint m=128;m;m/=2) {
        uint k=lane&(m-1),i=2*lane-k;
        uint2 w=t[2*s.n*j+k*(s.n/m)];
        uint x=a[i],y=a[i+m],z=b[i],v1=b[i+m];
        a[i]=plusmod(x,y,p); a[i+m]=shoup(minusmod(x,y,p),w.x,w.y,p);
        b[i]=plusmod(z,v1,p); b[i+m]=shoup(minusmod(z,v1,p),w.x,w.y,p);
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    a[lane]=uint((ulong(a[lane])*b[lane])%p);
    a[lane+128]=uint((ulong(a[lane+128])*b[lane+128])%p);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for(uint m=1;m<=128;m*=2) {
        uint k=lane&(m-1),i=2*lane-k;
        uint2 w=t[2*s.n*j+((-k*(s.n/m))&(2*s.n-1))];
        uint x=a[i],y=shoup(a[i+m],w.x,w.y,p);
        a[i]=plusmod(x,y,p); a[i+m]=minusmod(x,y,p);
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    u[base+lane]=a[lane]; u[base+lane+128]=a[lane+128];
}
