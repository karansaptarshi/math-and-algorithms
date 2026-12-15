"""Reproduce the concrete finite calculations in Extraction.md, without a CAS."""
from math import isqrt
from itertools import product

if not __debug__:
    raise RuntimeError('Assertions are required')

p = 65537
n,K,a = 32768,2047,10921
w,c,d = a-1,24,5
assert all(p%i for i in range(2,isqrt(p)+1))
assert p**9//2**128==65545
assert (p**9-1)%n==0
assert sum((c+1-j)*(w+1-j*K) for j in range(d+1))-(c+1)*n==95
assert w>=K*d

def U(W,j):
    return (2*j-1)*W-K*j*j

assert all(U(w,j)<U(w,j+1) for j in range(1,d))
for j1,j2 in product(range(1,d+1),repeat=2):
    if j1+j2>d:continue
    x,y=K*j1,K*j2
    assert U(x,j1)+U(y,j2)<=U(x+y,j1+j2)

u,v=U(w,d),(2*d-1)*c
assert (u,v)==(47105,216) and p>max(u,v)
e,l=2*w*c+2*u*v,v+2*c
assert (e,l)==(20873520,264)
den=a*a-n*K
num=n*(a*l+e+(n-K)*c)
assert den>0 and num//den==15378
outside=num//den+c+v
assert outside==15618
maxh=n-a+1
assert maxh==21848
rich=98
t=min(t for t in range(n+1) if rich*max(1,a-t)<=n-t)
assert t==10696
assert max((n-i)//max(1,a-i) for i in range(n+1))==maxh
H3=n-3*t+3*K
H4=n-4*t+6*K
assert (H3,H4)==(6821,2266)
count=max(2*maxh,n+2*H3,n+4*H4)+outside+d*(rich-1)
assert count==62513
assert n-(3*t-2*K)+3*K==10915<a
assert 3*maxh==65544
print('surplus',95,'U, V',u,v,'E, L',e,l)
print('nongraph',outside,'no spanning',count,'spanning',3*maxh)
