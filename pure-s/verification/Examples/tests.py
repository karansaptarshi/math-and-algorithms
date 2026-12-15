"""Independent formula checks. Python standard library only."""
import hashlib
from itertools import count, islice, product
from blind import addresses, stream, seed, isolate, counter, stack, increments, TAG
from terms import S, G, app, rewrite, serial, preorder, at, P, X
from monitor import GUARD, HDR, channels, counter_check
if not __debug__:raise RuntimeError('keep assertions on')

def clock(n):
    # Structural reference, independent of the closed form.
    a=b=0
    ld=0
    for growth in islice(increments(),n):
        p=[]
        c=a
        while c!=0:
            c,v=c
            p.append(v)
        assert growth=='1'+'0'*len(p)
        a,b=(p[::-1]+[b,(b,(a,b))])[:2]
        ld+=len(growth)
    print('Right-focus recurrence',n,'increments, depth',ld)

def target(bits):
    g=G
    p=''
    for bit,d in zip(bits,increments()):
        assert at(g,p)[0][0]==P
        for _ in range(3):g=rewrite(g,p)
        assert at(g,p+'00')==X
        g=rewrite(g,p+'001')
        if bit=='1':g=rewrite(g,p+'00')
        p+=d
    return g

def fields(raw):
    return tuple(''.join(map(str,ch)) for ch in channels(iter(raw)))

def test_short(i,N):
    it=stream(i)
    t=next(it)
    assert TAG not in serial(t)
    steps=0
    for j in range(1,N+1):
        w=bin(j)[3:]
        for _ in range(3+4*len(w)+w.count('1')):
            t=next(it);steps+=1
            assert TAG not in serial(t)
        t=next(it);steps+=1
        raw=serial(t)
        assert raw.count(TAG)==1
        window=''.join(isolate(iter(raw)))
        assert window.count(GUARD)==1
        assert fields(window)==(w,''.join(map(str,i)),w)
        g=serial(target(w))
        assert window==HDR+g+HDR*2+GUARD+serial(tail(i))+g
        t=next(it);steps+=1
        assert TAG not in serial(t)
    print('Initial length',len(i),'trials',N,'steps',steps,'final tokens',len(serial(t)),
        'sha256',hashlib.sha256(serial(t).encode()).hexdigest())

def tail(i):
    from terms import normal
    return normal(i+[1])

def counter_cases():
    cases=[
      ([],[('halt',)],(0,0)),
      ([1,1],[('halt',)],(0,2)),
      ([1,1,1],[('inc',1,1),('halt',)],(1,4)),
      ([1],[('dec',1,2,1),('inc',1,2),('halt',)],(2,1)),
      ([1],[('inc',0,1),('dec',0,1,2),('inc',1,3),('halt',)],(3,2)),
      ([1,1],[('dec',1,1,0),('halt',)],(1,0)),
      ([1],[('inc',1,0)],None)]
    for i,m,want in cases:
        ok=[(j,r) for j,t in enumerate(islice(stream(i),260)) if (r:=counter(m,t))]
        assert [v for j,v in ok]==([want] if want else [])
        print('Counter',[x[0] for x in m],len(i),ok)

def queue_case():
    # Single binary symbol 0. Empty feed, one symbol of final output.
    # Frame #0#0 in the original 1-bit code.
    m=dict(alphabet=1,start=0,halt=0,transitions=[[]])
    hits=[(j,r) for j,t in enumerate(islice(stream([0]),520)) if (r:=stack(m,t))]
    assert [v for j,v in hits]==[(0,[0])]
    print('One-turn stack',hits)

if __name__=='__main__':
    clock(100000)
    test_short([],28)
    test_short([1,0,1],14)
    test_short([0]*40+[1]*4+[0]*40,8)
    counter_cases()
    queue_case()
