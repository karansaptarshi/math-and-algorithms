"""Exact finite checks for an all-orders bound on the shifted Shallit determinant array."""
from pathlib import Path
from itertools import product
from collections import deque
import json
P=Path(__file__).resolve().parent
morphism={'1':'12','2':'23','3':'14','4':'32'}
def sub(w,k=1):
    for _ in range(k):w=''.join(morphism[c] for c in w)
    return w
pairs={sub('1',7)[i:i+2] for i in range(127)}
assert pairs==set('12 14 21 22 23 31 32 41 42'.split())
assert all(sub(v)[i:i+2] in pairs for v in pairs for i in range(3))
def all_factors(n):
    d=1;k=0
    while d+1<n:k+=1;d*=2
    out=set()
    for v in pairs:
        z=sub(v,k)
        for i in range(d):out.add(z[i:i+n])
    assert all(len(x)==n for x in out)
    return out
def parity(c):return int(c)&1
def has_no_binary_recurrence(word,d):
    # Direct GF(2) elimination on length-d context rows with a next-bit column.
    # Row 1 (zero input, output 1) witnesses an inconsistent system.
    base={};hist=0;mask=(1<<d)-1
    for i,c in enumerate(word):
        b=parity(c)
        if i>=d:
            row=(hist<<1)|b
            while row>=2:
                k=row.bit_length()
                if k not in base:base[k]=row;break
                row^=base[k]
            if row==1:return True
        hist=(hist*2+b)&mask
    return False
def no_symbol_predictor(w,t):
    symbols={c:(1<<i) for i,c in enumerate(morphism)}
    # The first output of any positive iterate is even only for source letter 2.
    head={c:parity(sub(c)[0]) for c in morphism}
    for c in morphism:assert head[c]==head[sub(c)[0]]
    table={};v=0;mask=(1<<(4*t))-1
    for i,c in enumerate(w):
        if i>=t:
            row=(v<<1)|head[c]
            while row>1:
                p=row.bit_length()
                if p not in table:table[p]=row;break
                row^=table[p]
            if row==1:return True
        v=(v*16+symbols[c])&mask
    return False
def independent_symbol_test(w,t):
    # Independent column-space membership test with bitsets indexed by positions.
    width=len(w)-t
    cols=[]
    for pos in range(t):
        for c in morphism:
            cols.append(sum(1<<i for i in range(width) if w[i+pos]==c))
    target=sum(1<<i for i in range(width) if w[i+t]!='2')
    pivots={}
    for v in cols:
        while v:
            b=v&-v
            if b not in pivots:pivots[b]=v;break
            v^=pivots[b]
    while target:
        b=target&-target
        if b not in pivots:return True
        target^=pivots[b]
    return False
def main():
    cert={}
    # d<=63: cover every fine bit string obtained from the finite source factor list.
    for d in range(1,64):
        strings=all_factors(7*d)
        assert all(has_no_binary_recurrence(w,d) for w in strings),d
        cert[d]=len(strings)
    cases={}
    for t,L in ((20,97),(23,140),(17,80)):
        fs=all_factors(L)
        assert all(no_symbol_predictor(w,t) and independent_symbol_test(w,t) for w in fs)
        cases[f'{t}/{L}']=len(fs)
    # L*2^k <= 7d whenever d (after removing an arbitrary common power of two)
    # belongs to the specified interval. Endpoints below are inclusive where needed.
    for left,right,t,L,bsize in [(64,80,20,97,4),(80,92,23,140,4),(92,128,17,80,8)]:
        assert L*bsize<=7*left and t*bsize>=right
    assert all(any(parity(c) for c in w) for w in all_factors(5))
    summary={'small_widths':cert,'coarse_cases_by_context_width_and_window_length':cases,
             'total_fine_windows':sum(cert.values()),'factor_pairs':sorted(pairs),
             'binary_zero_run_below_5':True}
    (P/'proof-check.json').write_text(json.dumps(summary,indent=2))
    print('verified',sum(cert.values()),'fine windows and',cases,flush=True)
if __name__=='__main__':main()
