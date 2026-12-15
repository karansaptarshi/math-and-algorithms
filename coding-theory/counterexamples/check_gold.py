"""Verify the second-fiber arithmetic and small examples in Goldilocks.txt."""

from collections import Counter
from itertools import combinations
from math import comb
from check_koala import locator, value, quotient


def ceildiv(a, b):
    return (a+b-1)//b


def rows():
    p = 2**64 - 2**32 + 1
    # Proth certificate, p=(2^32-1)*2^32+1.
    assert pow(7, (p-1)//2, p) == p-1
    q = p**3
    B = q // 2**128
    assert q < 2**256 and B == 18446744060824649733
    assert comb(64,32) < B and 2**58 < B
    for e in range(7,33):
        S = 2**e
        for j in (S//64-1, 3*S//128-2):
            assert 0 <= j <= 3*2**25 and 64*j >= S-64 and j*2 < 2**32
    s = 128
    for u,t0,J0,agreements in [
        (65,7687,18447548193055621712,[540672,1081345,4325383,2214596876]),
        (66,8317,18447366387210717726,[548863,1097728,4390918,2248150977])]:
        L = ceildiv(comb(126,u),128)
        t = 1 + (p-1)*B//L
        J = ceildiv(t*L,p-1)
        assert 1 <= t == t0 <= p-1
        assert J == J0 and J > B and s + 64*comb(J,2) < q
        print('list' if u==65 else 'MCA', 'L',L,'t',t,'J',J)
        for e,expected in zip([20,21,23,32],agreements):
            n=2**e
            assert (p-1)%n==0
            h=n//s
            r=h//t
            a=(u+1)*h-1+r
            assert a==expected
            print(f'n=2^{e}: a={a}, extra={r}, first unsafe radius at most {n-a}/{n}')


def small_example(mca):
    # The quotient family is explicitly enumerated. The selected small J
    # is checked on every coordinate of the lifted domain.
    p,s,h,m,t=257,16,16,8,8
    u=m+1+int(mca)
    omega=3
    assert pow(omega,128,p)==p-1
    D=[pow(omega,i,p) for i in range(s*h)]
    project={x:pow(x,h,p) for x in D}
    E=D[::h]
    b=E[1]
    spare=[x for x in D if project[x]==b]
    core=[x for x in D if project[x]==1][:-1]
    B=locator(core,p)
    grouped={}
    for U in combinations(E[2:],u):
        V=locator(U,p)
        grouped.setdefault(V[0],[]).append((U,V))
    L=ceildiv(comb(s-2,u),s)
    family=max(grouped.values(),key=len)[:L]
    assert len(family)==L
    C=family[0][1]
    W={y:value(C,y,p)*pow(y,-1,p)%p for y in E}
    pool=[]
    for U,V in family:
        P=[(c-v)%p for c,v in zip(C[1:-1],V[1:-1])]
        assert len(P)==m+int(mca) and value(P,b,p)!=W[b]
        pool.append((U,P,value(P,b,p)))
    top=[v for v,_ in Counter(v for _,_,v in pool).most_common(t)]
    J=ceildiv(t*L,p-1)
    keep=[(U,P) for U,P,v in pool if v in top][:J]
    assert len(keep)==J and J>=2
    r=h//t
    word={x:W[project[x]] for x in D}
    for j,v in enumerate(top):
        for x in spare[j*r:(j+1)*r]:
            word[x]=v
    if mca:
        assert s+m*comb(J,2)<p
        alpha=next(a for a in range(p) if a not in E and
                   len({value(P,a,p) for U,P in keep})==J)
    for U,P in keep:
        if mca:
            z=value(P,alpha,p)
            Q=quotient(P,alpha,p)
            target=lambda x: (word[x]-z)*pow(project[x]-alpha,-1,p)%p
        else:
            Q=P
            target=lambda x: word[x]
        assert h*(len(Q)-1)+len(B)-1 < m*h
        hits=[x for x in D if value(B,x,p)*(value(Q,project[x],p)-target(x))%p==0]
        assert len(hits)>=(u+1)*h-1+r and len(set(hits)&set(spare))>=r
    print('MCA' if mca else 'list','small check: J',J,'extra',r,'a',(u+1)*h-1+r)


if __name__=='__main__':
    rows()
    small_example(False)
    small_example(True)
