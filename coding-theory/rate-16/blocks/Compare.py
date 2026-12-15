from fractions import Fraction
from math import comb, isqrt, ceil

def dkt(n,k,A):
    D = k-1
    rho = Fraction(D,n)
    assert 9*A*A >= 0 and 36*A*A > 49*n*D # m=3, A/n > 7/6 sqrt(rho)
    t=Fraction(7,2)
    B=isqrt(int(t*t/rho))
    if B*B==t*t/rho:B-=1
    H=ceil(t*t/(3*rho))-1
    psi=1+(2*D-1)*(2*B-1)+2*max(0,B-2*D-1)
    out=(2*B-1)*H+Fraction(n-k+1,A-k+1)*(B+H*psi)+(n-k)*B
    return B,H,out.numerator//out.denominator

k=2048
n=16*k
q=65537**9
R=(43*k+1)//4
S=(828*k)//77
b=q//2**128
print('n k R S budget Johnson',n,k,R,S,b,n-isqrt(k*n))
for r in [10*k,10*k+1,21845,21847,21848,21852,R,S]:
    A=n-r
    m=(n-k+2)//(A-k+1)
    N=m*(r+1)
    print('r A m stack-count q-sufficient DKT-B,H,floor(E)',r,A,m,N,q>N*N+m*n,dkt(n,k,A))
    assert m==(2 if r==10*k else 3)
    assert q>N*N+m*n
    assert 0<k/n<1 and A*A>k*n
    assert 3*(A-k)+k<=n
    assert 4*n*n>comb(3*(r+1),2)
assert 3*21848<=b<3*21849
