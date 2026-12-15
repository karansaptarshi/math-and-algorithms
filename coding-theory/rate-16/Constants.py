"""Exact finite computations for Threshold.tex. Python 3.9+, no libraries needed."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
h = F(1023, 1024)
table = [(F(6), 3, 10, [2721,1182,437,7]),
         (F(53,10), 5, 30, [20455,10989,5409,2508,1202,25]),
         (F(21,4), 5, 47, [32414,17446,8573,3969,1941,42])]

for index,(alpha,d0,c0,limits) in enumerate(table):
    delta=sum((c0+1-j)*(alpha-j) for j in range(d0+1))-16*(c0+1)
    assert delta>=0 and alpha>d0
    out=[]
    for b in range(d0+1):
        d,c=d0-b,c0-b
        if d:
            w=alpha-b*h
            u=(2*d-1)*w-h*d*d
            v=(2*d-1)*c
            assert 0<u<23 and w>=d*h
            e=2*w*c+2*u*v
            y=v+c+16*(alpha*(v+c)+e+(16-h)*c)/(alpha**2-16)
            total=int(y)+159*d
        else:
            total=c
        assert total==limits[b]
        out.append(total)
    print(str(alpha), "dimension surplus coefficient",str(delta),"caps",out)
    if index==0:
        assert all(out[b] < (23-10*b)*1024 for b in range(3))
        assert 6-F(10,159)>F(593,100)
        assert 16+2*(16-3*F(593,100)+3)+F(out[3],1024) < 23
        assert (16-3*F(593,100)+2)+3<6
    else:
        assert alpha-F(16-alpha,159)>F(517,100)
        r0=10 if index==1 else F(107,10)
        assert all(out[b] < (3-b)*r0*1024 for b in range(3))
        assert max(out[3:])<5*1024
        for b in range(3,6):
            j=min(4,b)
            missing=16-j*F(517,100)+j*(j-1)//2
            assert 16+(b-1)*missing+F(out[b],1024)<30

# Concrete subcase. All retained rows come from a single residual relation.
p=65537
q=p**9
n,k=32768,2048
K=k-1
assert all(p%j for j in range(2,isqrt(p)+1)) and (q-1)%n==0
assert p>23*k and q>=4*n*n
assert q>>128==65545
assert 20*k+(10*k+2)//3<=q>>128<3*(43*k//4+1)
assert (q>>128)//3-1==21847
assert 3*21848==65544 and 3*21849==65547
a=10921
w,c,d=a-1,24,5
assert sum((c+1-j)*(a-j*K) for j in range(d+1))-(c+1)*n==95
U=(2*d-1)*w-K*d*d
V=(2*d-1)*c
E=2*w*c+2*U*V
L=264
bound=n*(a*L+E+(n-K)*c)//(a*a-n*K)
assert (U,V,E,bound,bound+V+c)==(47105,216,20873520,15378,15618)
print("subcase",p,q,"budget",q>>128,"U,V,E,s,exception cap",U,V,E,bound,bound+V+c)

# Small-characteristic exclusion in the dyadic budget window.
seen=set()
for j in range(10,41):
    k=2**j
    n=16*k
    lo=20*k+(10*k+2)//3
    hi=3*(43*k//4+1)
    assert 4*n*n<23*k*2**128<lo*2**128<hi*2**128<33*k*2**128<2**180
    for e in range(1,180):
        step=n//(e&-e)
        for i in range(1,(23*k+1)//step+1):
            for v in [i*step-1,i*step+1]:
                if v>23*k or pow(v,e,n)!=1 or (v.bit_length()-1)*e>180:continue
                if 23*k*2**128<=v**e<33*k*2**128:seen.add(v)
assert sorted(seen)==[327679,327681,393215,393217,67108863,67108865,2**43-1,2**43+1]
for v,j in zip(sorted(seen),[11,3,5,11,3,5,431,3]):
    assert 1<j<v and v%j==0
    print("rejected",v,"divisor",j)
