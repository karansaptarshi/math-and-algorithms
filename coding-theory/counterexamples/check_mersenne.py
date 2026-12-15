"""Independent finite checks for the Mersenne-31 rows of ePrint 2026/1479.

Run with Python 3.9+ and assertions enabled. No third-party dependencies.
The actual large lists are obtained by counting. This program checks the
integer certificate, the full set of possible quotient domains in that row,
and a complete small version including both word constructions.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, isqrt


def ceildiv(a, b):
    return -(-a // b)


def integer_certificate():
    p = 2**31 - 1
    assert all(p % d for d in range(2, isqrt(p) + 1))
    n, h, m, u = 2**21, 2048, 512, 545
    k, s = n // 2, n // h
    q, budget = p**4, p**4 >> 100
    assert (s, k, m * h, budget) == (1024, 1048576, 1048576, 16777215)
    r = u - m - 1
    # Matching r-2 top nonleading entries and two evaluations.
    assert (u - 1 - (r - 2) - 2) * h == k
    groups = p ** (r - 2) * ((p - 1) // 2)**2
    N = comb(s, u)
    L = ceildiv(N, groups)
    L_fixed = ceildiv(comb(s - 1, u - 1), groups)
    assert ceildiv(N, p**r) == 12769758
    assert (L - 1) * groups < N <= L * groups
    assert L == 51079032 > budget
    assert L_fixed == ceildiv(u * L, s) == 27185618 > budget
    assert k * comb(L, 2) < q - n
    assert u * h == 1116160 >= 1116024  # MCA
    assert u * h - 1 == 1116159 >= 1116023  # list
    print("M31 integer check: MCA", L, "list", L_fixed, "budget", budget)
    print("Lower bound on fully separating poles:", q - n - k * comb(L, 2))


# F_{p^2}=F_p[i], i^2=-1. These routines are used for the torus only,
# plus the final pole conversion in the small example.
def mul(z, w, p):
    a, b = z
    c, d = w
    return (a*c - b*d) % p, (b*c + a*d) % p


def sub(z, w, p):
    return (z[0]-w[0]) % p, (z[1]-w[1]) % p


def inv(z, p):
    a, b = z
    t = pow((a*a + b*b) % p, -1, p)
    return (a*t) % p, (-b*t) % p


def power(z, exponent, p):
    x = (1, 0)
    while exponent:
        if exponent & 1:
            x = mul(x, z, p)
        z = mul(z, z, p)
        exponent //= 2
    return x


def generator(p):
    assert p % 4 == 3 and (p+1) & p == 0
    for t in range(1, p):
        g = mul((1, t), inv((1, -t), p), p)
        if power(g, (p+1)//2, p) == (p-1, 0):
            assert power(g, p+1, p) == (1, 0)
            return g
    raise AssertionError("missing norm-one generator")


def check_all_quotient_domains():
    p, n, h = 2**31-1, 2**21, 2048
    g = generator(p)
    index = (p+1) // n
    s = n // h
    step = power(g, index * h // 2, p)
    assert power(step, s, p) == (p-1, 0)
    # Each coset is g^j H. Exclude 0,index/2. Inversion pairs j and -j.
    for j in range(1, index//2):
        v = power(g, j*h//2, p)
        seen = set()
        for _ in range(s):
            a, b = v
            y = (a*a - b*b) % p
            assert (a*a + b*b) % p == 1
            assert (y+1-2*a*a) % p == (y-1+2*b*b) % p == 0
            assert y != 1 and y != p-1
            seen.add(y)
            v = mul(v, step, p)
        assert len(seen) == s
    print("Quotient domains checked:", index//2 - 1, "each with", s, "distinct values")


# Coefficient lists are in ascending degree order. Polynomials in the next
# routines have prime-field coefficients.
def locator(roots, p):
    a = [1]
    for y in roots:
        a = [((a[j-1] if j else 0) - (a[j]*y if j < len(a) else 0)) % p
             for j in range(len(a)+1)]
    return a


def evaluate(a, x, p):
    z = 0
    for coefficient in reversed(a):
        z = (z*x + coefficient) % p
    return z


def divide_monic(a, b, p):
    assert b[-1] == 1
    a = a.copy()
    c = [0] * (len(a)-len(b)+1)
    for j in reversed(range(len(c))):
        c[j] = a[j+len(b)-1]
        for i, t in enumerate(b):
            a[j+i] = (a[j+i] - c[j]*t) % p
    assert not any(a)
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c


def compose_T2(poly, p):
    out = [0] * (2*len(poly)-1)
    for i, a in enumerate(poly):
        for j in range(i+1):
            out[2*j] = (out[2*j] + a*comb(i, j)*2**j*(-1)**(i-j)) % p
    return out


def evaluate_ext(poly, x, p):
    z = (0, 0)
    for a in reversed(poly):
        z = mul(z, x, p)
        z = ((z[0]+a) % p, z[1])
    return z


def pole_quotient(poly, pole, p):
    # Synthetic division produces (P(X)-P(pole))/(X-pole).
    out, carry = [], (0, 0)
    for a in reversed(poly[1:]):
        carry = mul(carry, pole, p)
        carry = ((carry[0]+a) % p, carry[1])
        out.append(carry)
    return out[::-1]


def check_toy():
    p, n, h, k, u = 127, 32, 2, 16, 11
    g = generator(p)
    D = {power(g, 1+4*j, p)[0] for j in range(n)}
    Y = {x: (2*x*x-1) % p for x in D}
    assert len(D) == n and set(Counter(Y.values()).values()) == {h}
    values = sorted(set(Y.values()))
    groups = defaultdict(list)
    for S in combinations(values, u):
        v = locator(S, p)
        group = evaluate(v, 1, p), evaluate(v, -1, p)
        assert 0 not in group
        groups[group].append((S, v))
    assert sum(map(len, groups.values())) == comb(n//h, u)
    assert len(groups) <= ((p-1)//2)**2
    block = max(groups.values(), key=len)
    C = block[0][1]
    word = {x: evaluate(C, y, p)*pow(y*y-1, -1, p) % p for x, y in Y.items()}
    candidates = []
    for S, V in block:
        top = [(a-b) % p for a, b in zip(C, V)]
        P = compose_T2(divide_monic(top, [-1, 0, 1], p), p)
        assert len(P) <= k+1
        agrees = {x for x in D if evaluate(P, x, p) == word[x]}
        assert agrees == {x for x, y in Y.items() if y in S}
        assert len(agrees) == u*h
        candidates.append((P, agrees))
    L = len(candidates)
    assert len({tuple(P) for P, _ in candidates}) == L >= 2

    # Puncture a single common point for the dimension-k list.
    alpha = max(sorted(D), key=lambda x: sum(x in A for _, A in candidates))
    new_word = {x: (word[x]-word[alpha])*pow(x-alpha, -1, p) % p
                for x in D if x != alpha}
    new_word[alpha] = 0
    results = set()
    for P, A in candidates:
        if alpha not in A:
            continue
        dividend = P.copy()
        dividend[0] = (dividend[0]-word[alpha]) % p
        Q = divide_monic(dividend, [-alpha, 1], p)
        assert len(Q) <= k
        assert sum(evaluate(Q, x, p) == new_word[x] for x in D) >= u*h - 1
        results.add(tuple(Q))
    assert len(results) >= ceildiv(L*u, n//h)

    # Find a single separating pole and check every claimed slope independently.
    assert k * comb(L, 2) < p**2 - n
    for z in range(p**2):
        pole = divmod(z, p)
        if pole[1] == 0 and pole[0] in D:
            continue
        slopes = [evaluate_ext(P, pole, p) for P, _ in candidates]
        if len(set(slopes)) == L:
            break
    else:
        raise AssertionError("missing separating pole")
    for (P, A), slope in zip(candidates, slopes):
        Q = pole_quotient(P, pole, p)
        assert len(Q) <= k
        for x in D:
            mixed = mul(sub((word[x], 0), slope, p), inv(sub((x, 0), pole, p), p), p)
            y = (0, 0)
            for c in reversed(Q):
                a, b = mul(y, (x, 0), p)
                y = (a+c[0]) % p, (b+c[1]) % p
            assert (y == mixed) == (x in A)
    print("Toy F127: subsets", comb(n//h, u), "classes", len(groups),
          "distinct slopes", L, "shortened list", len(results))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run this verifier.")
    integer_certificate()
    check_all_quotient_domains()
    check_toy()
