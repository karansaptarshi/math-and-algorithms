"""Compare the two folding constraints and the direct list count."""
from math import comb
if not __debug__:
    raise RuntimeError("Enable assertions")
p=2**31-1
e=(p-1)//2
ceiling=lambda a,b:-(-a//b)
cap=p**4>>100
assert cap==16777215
for j,target in enumerate([(12769758,6796405),(25539516,13592809),(51079032,27185618)]):
    L=ceiling(comb(1024,545),p**(32-j)*e**j)
    lower=ceiling(545*L,1024)
    assert (L,lower)==target
    print('Restrictions',j,'MCA',L,'List',lower)
    assert (L>cap)==(j>=1) and (lower>cap)==(j==2)
n,k,h=2**21,2**20,2048
assert n+k*L**2<p**4 and 512*h==k and 545*h==1116160
assert ceiling(comb(1023,544),p**30*e**2)==lower
assert 511*h+h-1==k-1 and 544*h+h-1==1116159
print('Direct list check',lower)
p=2**31-2**24+1
assert 8*139775+7==1118207 and 8*2**17==k
assert 2**59+1>p**6>>128
print('Lifted earlier supports',8*139775+7,'selected slopes',2**59+1)
