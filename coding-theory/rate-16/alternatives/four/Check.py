"""Finite arithmetic checks for Extraction.tex, standard Python 3 only."""
if not __debug__:
    raise SystemExit("Assertions required")
n,a,K,W=32768,10921,2047,10920
N=sum((35-j)*(W+1-K*j) for j in range(5))
assert N==1146925 and 35*n==1146880 and N>35*n
U=max((2*d-1)*W-K*d*d for d in range(1,5))
V=7*34
assert U==43688 and V==238 and 65537>U
E=4*W*34+6*U*V
assert E==63871584
s=(2*E+n*(V+68))//(a-K)
assert s==15525
ex=34+V+4+(4*102+12*34)+s
assert ex==16617 and ex<=18000
print("interpolation",N,35*n,"U,V",U,V,"one chart",E,"residual",s,"exceptions",ex)
t=(256*a-n+254)//255
assert t==10836
assert 3*t-3*K==26367 and 4*t-6*K==31062
assert 3*t-2*K>21847+3*K
assert max(2*(n-a+1),26367+3*(n-26367),31062+5*(n-31062))==45570
assert 45570+5*255+18000<65545
assert (65537**9>>128)==65545
for r in (21847,21848):
    assert 3*(n-r-1)<=n and n-r-1>K
    assert (n-2048+2)//(n-r-2048+1)==3
    assert (3*(r+1))**2<65537**9
    print("radius",r,"lower",3*(r+1))
assert 3*21848==65544 and 3*21849==65547
