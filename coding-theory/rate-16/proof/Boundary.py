"""Enumerate slopes at the first jump using actual extension-field arithmetic.

Python 3.9+, standard library. A vector (u0,...,u8) denotes sum ui*alpha**i
modulo alpha**9 + alpha + 10 over the field with 65537 elements. The common
core locator is omitted after cancellation, since it is a nonzero base-field
scalar on every tested site.
"""
from Example import p, n, k, q, irreducible, fingerprint
from math import isqrt

if not __debug__:
    raise RuntimeError('Keep assertions enabled')


def negative_power(v):
    """Return -v**65536 modulo alpha**9+alpha+10."""
    z = v + [0]*(9-len(v))
    for _ in range(16):
        out = [0]*17
        for i, a in enumerate(z):
            out[i+i] += a*a
            twice = a+a
            for j in range(i):
                out[i+j] += twice*z[j]
        for h in range(16,8,-1):
            out[h-9] -= 10*out[h]
            out[h-8] -= out[h]
        z = [a%p for a in out[:9]]
    return tuple(-a%p for a in z)


def run():
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert irreducible([10,1]+[0]*7+[1])
    sites = [pow(9,i,p) for i in range(n)]
    assert len(set(sites)) == n and pow(9,n,p) == 1 and (q-1)%n == 0
    r = 10*k
    a = n-r
    c = sites[k-3:k]
    assert n == k+3*(a-k)
    assert (n-k+2)//(a-k+1) == 2

    # Labels t_i = alpha**i and private parameters u_i = alpha**(3+i).
    # Multiplying by V would give a degree <= k-1 message.
    def graph(i,x):
        j,l = (i+1)%3,(i+2)%3
        g = [0]*6
        g[j] = (x-c[l])*pow(c[j]-c[l],-1,p)%p
        g[l] = (x-c[j])*pow(c[l]-c[j],-1,p)%p
        g[3+i] = (x-c[j])*(x-c[l])%p
        return g

    counts = [k-3]*3
    slopes = {}
    directions = set()
    for b in range(k-3,n):
        x = sites[b]
        if b<k:
            h = [0]*6
            h[b-(k-3)] = 1
        else:
            h = graph((b-k)//(a-k),x)
        for i in range(3):
            g = graph(i,x)
            if h == g:
                counts[i] += 1
                continue
            v = [(u-w)%p for u,w in zip(h,g)]
            unit = pow(next(y for y in v if y),-1,p)
            d = tuple(y*unit%p for y in v)
            assert d not in directions
            directions.add(d)
            z = negative_power(v)
            assert any(z) and z not in slopes
            slopes[z] = (b,i)
    assert counts == [a-1]*3
    assert len(directions)==len(slopes)==3*(r+1)==61443
    print('n, k, a, r',n,k,a,r,'labels',c)
    print('joint counts',counts,'shifted comparison',2*(r+1))
    print('distinct projective directions',len(directions),'distinct field slopes',len(slopes))
    print('sorted slope records SHA256',fingerprint(sorted(slopes.items())))


if __name__ == '__main__':
    run()
