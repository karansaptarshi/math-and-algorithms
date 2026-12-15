"""Explicit subgroup construction. Python 3.9+, standard library, assertions on."""
from hashlib import sha256
from math import isqrt
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
p = 65537
n, k, r = 32768, 2048, 21848
ell = n - r - 1
q = p**9


def trim(a):
    a = [x % p for x in a]
    while a and not a[-1]:
        a.pop()
    return a


def rem(a, b):
    a = trim(a)
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        j = len(a) - len(b)
        for i, x in enumerate(b):
            a[i+j] -= c*x
        a = trim(a)
    return a


def mul(a, b, modulus):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return rem(c, modulus)


def irreducible(modulus):
    # A degree-nine monic divides X^(p^9)-X and has no degree-1 or
    # degree-3 factor iff irreducible. The first polynomial is squarefree.
    x = [0, 1]
    y = x
    for d in range(1, 10):
        t = y
        for _ in range(16):
            t = mul(t,t,modulus)
        y = mul(t,y,modulus)  # p = 2^16+1
        if d == 3:
            a, b = modulus, trim(y + [0, 0])
            b += [0] * max(0, 2-len(b))
            b[1] -= 1
            b = trim(b)
            while b:
                a, b = b, rem(a, b)
            if len(a) != 1:
                return False
    return y == x


def fingerprint(values):
    return sha256(json.dumps(values,separators=(",",":")).encode("ascii")).hexdigest()


def main():
    assert all(p % i for i in range(2, isqrt(p)+1))
    modulus = next([c,1]+[0]*7+[1] for c in range(1,p)
                   if irreducible([c,1]+[0]*7+[1]))
    print("modulus coefficients, low first",modulus)
    sites = [pow(9,i,p) for i in range(n)]
    assert len(set(sites)) == n and pow(9,n,p) == 1 and (q-1)%n == 0
    assert ell >= k and k > 1 and 3*ell <= n
    # A pair (a,b) encodes a+b*alpha for the root alpha of modulus.
    # All products below have at most one nonconstant factor in alpha.
    words = []
    slopes = {}
    classes = [[],[],[]]
    for i, x in enumerate(sites):
        h = i//ell
        assert 0 <= h <= 3
        F0, F1, G = h*h % p, x*h % p, h
        words.append([x,F0,F1,G])
        for t in range(3):
            # A_t(X) = t^2 + alpha*t*X and B_t(X) = t.
            A0, A1, B = t*t % p, x*t % p, t
            if (F0, F1, G) == (A0, A1, B):
                classes[t].append(i)
                continue
            assert G != B
            inv = pow(G-B,-1,p)
            z = ((A0-F0)*inv % p, (A1-F1)*inv % p)
            assert z == ((-h-t)%p, -x%p)
            assert (F0 + z[0]*G - A0 - z[0]*B)%p == 0
            assert (F1 + z[1]*G - A1 - z[1]*B)%p == 0
            assert z not in slopes
            slopes[z] = (i,t)
    assert all(indices == list(range(j*ell,(j+1)*ell)) for j,indices in enumerate(classes))
    assert len(slopes) == 3*(r+1) == 65547 and len(slopes)*2**128 > q
    # Each z matches A_t+z B_t at ell joint sites and index i. A second
    # message of degree < k fitting G there must equal t, impossible at i.
    print("field size",q,"budget",q>>128)
    print("length",n,"dimension",k,"errors",r,"agreements",ell+1)
    print("joint class sizes",list(map(len,classes)),"spare",n-3*ell)
    print("distinct certified slopes",len(slopes))
    records = [[*z,*slopes[z]] for z in sorted(slopes)]
    print("word SHA256",fingerprint(words))
    print("witness SHA256",fingerprint(records))
    if len(sys.argv) == 2:
        with Path(sys.argv[1]).open('x') as f:
            json.dump(dict(modulus=modulus,p=p,k=k,r=r,words=words,slopes=records),
                      f,separators=(',',':'))
            f.write('\n')


if __name__ == "__main__":
    main()
