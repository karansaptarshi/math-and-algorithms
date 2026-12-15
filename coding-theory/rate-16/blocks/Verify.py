"""Exact modular checks of the projective mismatch construction."""
from math import comb
from random import Random
p=2147483647
rng=Random(116)
def inv(x):return pow(x,-1,p)
def basis(roots,x):
    ans={}
    for i in roots:
        v=1
        for j in roots:
            if j!=i:v=v*(x-j)*inv(i-j)%p
        ans[i]=v
    return ans
def sub(l,r):
    return {a:v for a in set(l)|set(r) if (v:=(l.get(a,0)-r.get(a,0))%p)}
def run(name,k,A,E,cycle=False):
    d=3 if cycle else len(E[0])
    m=len(E)
    labels=sorted(set().union(*E))
    b=len(labels)
    L=A-k-int(not cycle)
    n=k-d+b+m*L
    assert labels==list(range(b)) and L>=0
    # A shifted set reduces dependence on symmetric labels.
    coords=rng.sample(range(p),n-k+d)
    def graph(i,x):
        pts=[coords[j] for j in E[i]]
        vals=basis(pts,x)
        out={j:vals[coords[j]] for j in E[i]}
        if cycle:out[i+b]=(x-pts[0])*(x-pts[1])%p
        return out
    N=m*(n-A+1)
    assert max(N,comb(N,2))<p
    assert len(coords)==b+m*L
    actual=[]
    counter=[k-d]*m
    directions=set()
    for sid,x in enumerate(coords):
        rec={sid:1} if sid<b else graph((sid-b)//L,x)
        for i in range(m):
            e=sub(rec,graph(i,x))
            if not e:
                counter[i]+=1
                continue
            lead=inv(e[min(e)])
            z=tuple(sorted((a,v*lead%p) for a,v in e.items()))
            assert z not in directions,(sid,i,z)
            directions.add(z)
            actual.append(e)
    assert counter==[A-1]*m and len(directions)==N
    def dot(e,y):return sum(y[i]*v for i,v in e.items())%p
    for _ in range(30):
        f=[rng.randrange(p) for _ in range(m+b)]
        g=[rng.randrange(p) for _ in range(m+b)]
        if all(dot(e,g) for e in actual):
            slopes={-dot(e,f)*inv(dot(e,g))%p for e in actual}
            if len(slopes)==N:break
    else:raise AssertionError('retry exhausted')
    old=(n-k+2)//(A-k+1)
    print(name, 'n k A',n,k,A,'m b',m,b,'prior m',old,'distinct directions and slopes',N)
for m in (3,4,6,9):
    run('cycle',12,72,[(i,(i+1)%m) for i in range(m)],True)
# Steiner triple system on F_3^2.
E=[tuple(sorted({3*x+(a*x+c)%3 for x in range(3)})) for a in range(3) for c in range(3)]
E += [tuple(range(3*x,3*x+3)) for x in range(3)]
run('STS9',9,24,E)
# d=4,t=1 affine-plane blocks over an auxiliary field.
E=[tuple(5*x+(a*x+c)%5 for x in range(4)) for a in range(5) for c in range(5)]
run('affine4',8,12,E)
