"""Small step-by-step chronological simulation without source trajectories.

For CPU speed skip the non-display instants and memoize short subword
serializations. The regular framing filter is accelerated with str.find.
Both shortcuts are tested against direct full scans.
"""
from itertools import islice
from terms import serial,preorder
from monitor import GUARD
from prefix import stack_check,orbit
from blind import TAG,candidates

def flatten(t,depth,memo):
    # Reuse signatures of repeated bounded-depth portions. Avoid caching
    # huge flattened subtrees, which would have quadratic total length.
    if t is None:
        yield 's'
        return
    if depth and depth%13:
        yield '@'
        yield from flatten(t[0],depth+1,memo)
        yield from flatten(t[1],depth+1,memo)
    else:
        tag=id(t)
        v=memo.get(tag)
        if v is None:
            v='@'+''.join(flatten(t[0],depth+1,memo))+''.join(flatten(t[1],depth+1,memo))
            if len(v)<120000:memo[tag]=v
        yield v

def gate_times():
    j=0
    for w in candidates():
        j+=5+4*len(w)+w.count('1')
        yield j-1

def run(inputs,m,budget):
    states=orbit(inputs)
    q=0
    for n in islice(gate_times(),budget):
        t=next(islice(states,n-q,None))
        q=n+1
        raw=''.join(flatten(t,0,{}))
        initial=serial(t[0])
        assert raw.startswith('@'+initial)
        i=raw.find(TAG)
        assert i>=0 and raw.find(TAG,i+1)<0
        a=raw.index(GUARD,i+len(TAG))
        b=raw.index(GUARD,a+len(GUARD))
        small='@'+initial+raw[i:b+len(GUARD)]
        r=stack_check(m,iter(small),terminal=False)
        if r is not None:
            # Full single-pass scan. No lookup of scheduled subtrees.
            assert r==stack_check(m,preorder(t),terminal=False)
            print('S step',n,'raw length',len(raw),'control and queue',r)
            yield n,r

if __name__=='__main__':
    m=dict(start=0,alphabet=1,halt=2,transitions=[[(1,[0])],[(2,[0])]])
    rows=list(run([0],m,300))
    assert [r for j,r in rows]==[(0,[0]),(1,[0]),(2,[0])]
    print('All 300 gate snapshots read, all three successes confirmed by the literal raw stream.')
