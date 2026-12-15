"""Integer checks and a small, explicit example for Koala-counterexample.pdf."""

from itertools import combinations
from math import comb, isqrt


def check_rows():
    p = 2**31 - 2**24 + 1
    assert all(p % d for d in range(2, isqrt(p) + 1))
    q = p**6
    n = 2**21
    assert q < 2**256 and (p - 1) % n == 0
    budget = q // 2**128
    assert budget == 274980728111395087
    print('KoalaBear sextic field order', q)
    print('128-bit budget', budget)
    for denominator, s, u, expected_a, expected_count in [
        (2, 512, 272, 1118207, 4009245024241067461),
        (4, 128, 35, 589823, 85944656296020411540),
        (8, 128, 18, 311295, 25460924804916891029),
        (16, 512, 38, 159743, 367671001583560755),
    ]:
        assert n % s == (p-1) % s == s % denominator == 0
        h, m = n // s, s // denominator
        k = m*h
        assert k <= 2**40 and k*denominator == n
        assert 1 <= m and m + 2 <= u < s
        keys = s*p**(u-m-2)
        count = (comb(s-1,u) - 1) // keys + 1
        assert count == expected_count and count > budget
        assert s + m*comb(count, 2) < q
        a = (u+1)*h - 1
        assert a == expected_a and k+h-1 < a <= n
        assert (h-1) + (m-1)*h == k-1
        if denominator == 2:
            assert a > 1116048 and n-a == 978945
            assert (u+1)*512 - 1 == 139775
        print(f'1/{denominator:2d}, s={s}, u={u}, h={h:5d}, a={a}, n-a={n-a}, count={count}')


def value(poly, x, p):
    y = 0
    for c in reversed(poly):
        y = (y*x + c) % p
    return y


def locator(points, p):
    poly = [1]
    for x in points:
        poly = [(a - b*x) % p for a, b in zip([0] + poly, poly + [0])]
    return poly


def quotient(poly, a, p):
    # Return (P(Y)-P(a))/(Y-a) with coefficients ordered from low to high.
    result = []
    b = 0
    for c in reversed(poly[1:]):
        b = (b*a + c) % p
        result.append(b)
    return result[::-1]


def interpolate_value(points, values, x, p):
    y = 0
    for i in points:
        numerator, denominator = 1, 1
        for j in points:
            if i != j:
                numerator = numerator*(x-j) % p
                denominator = denominator*(i-j) % p
        y += values[i]*numerator*pow(denominator, -1, p)
    return y % p


def check_example(p=786433, s=16, h=4, m=8, u=10):
    assert all(p % d for d in range(2, isqrt(p)+1))
    n, k, a = s*h, m*h, (u+1)*h-1
    assert (p-1) % n == 0 and n & (n-1) == 0
    zeta = next(pow(b, (p-1)//n, p) for b in range(2, p)
                if pow(b,(p-1)//2,p) != 1)
    D = [pow(zeta,i,p) for i in range(n)]
    E = D[::h]
    assert len(set(D)) == n and len(E) == s
    project = {x:pow(x,h,p) for x in D}
    assert all(sum(project[x]==y for x in D) == h for y in E)
    classes = {}
    for U in combinations(E[1:], u):
        v = locator(U,p)
        key = tuple([v[0]] + v[m+2:u])
        classes.setdefault(key, []).append((U,v))
    count = (comb(s-1,u) - 1)//(s*p**(u-m-2)) + 1
    assert count > 1 and s + m*comb(count,2) < p
    family = max(classes.values(),key=len)[:count]
    assert len(family) == count
    C = family[0][1]
    polys = []
    for U,v in family:
        diff = [(c-d)%p for c,d in zip(C,v)]
        assert not diff[0] and not any(diff[m+2:])
        P = diff[1:m+2]
        assert {y for y in E if value(P,y,p)*y%p == value(C,y,p)} == set(U)
        polys.append(P)
    alpha = next(b for b in range(p) if b not in E and
                 len({value(P,b,p) for P in polys})==count)
    core = D[::s][:-1]
    B = locator(core,p)
    f,g = {},{}
    for x in D:
        y = project[x]
        g[x] = -value(B,x,p)*pow(y-alpha,-1,p)%p
        f[x] = -g[x]*value(C,y,p)*pow(y,-1,p)%p
    slopes = set()
    for (U,_),P in zip(family,polys):
        gamma = value(P,alpha,p)
        slopes.add(gamma)
        Q = quotient(P,alpha,p)
        assert len(Q) <= m and h*(len(Q)-1)+len(B)-1 < k
        hits = [x for x in D if (f[x]+gamma*g[x])%p ==
                value(B,x,p)*value(Q,project[x],p)%p]
        assert len(hits) == a
        assert set(hits) == set(core) | {x for x in D if project[x] in U}
        assert any(interpolate_value(hits[:k],g,x,p) != g[x] for x in hits[k:])
    assert len(slopes) == count
    print(f'Full small check: p={p}, n={n}, k={k}, a={a}, alpha={alpha}, {count} bad slopes')


if __name__ == '__main__':
    check_rows()
    check_example()
