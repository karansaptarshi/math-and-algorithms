"""Independent Berlekamp–Massey audit of the small widths; direct determinant spot checks."""
from pathlib import Path
import json,random
from proof_check import all_factors,parity,sub
def bm(word,d):
    c=b=1;l=0;old=-1;hist=0
    for i,bit in enumerate(word):
        hist=2*hist+bit
        if (c&hist).bit_count()%2:
            save=c;c^=b<<(i-old)
            if 2*l<=i:l,b,old=i+1-l,save,i
        if l>d:return True
    return False
def odd(bits,d):
    rows=[sum(x<<j for j,x in enumerate(bits[i:i+d])) for i in range(d)]
    for j in range(d):
        p=next((i for i in range(j,d) if rows[i]&(1<<j)),None)
        if p is None:return False
        rows[j],rows[p]=rows[p],rows[j]
        for i in range(j+1,d):
            if rows[i]&(1<<j):rows[i]^=rows[j]
    return True
if __name__=='__main__':
    count=0
    for d in range(1,64):
        for w in all_factors(7*d):
            assert bm(map(parity,w),d);count+=1
    rng=random.Random(20261123);bits=list(map(parity,sub('1',15)))
    for _ in range(120):
        n=rng.randrange(1,37);s=rng.randrange(0,len(bits)-12*n)
        assert any(odd(bits[s:],d) for d in range(n,6*n+1))
        assert any(odd(bits[t:],n) for t in range(s,s+5*n))
    print('Independent recurrence checks:',count,'; direct determinant interval pairs:',120)
