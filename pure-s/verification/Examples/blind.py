"""One data-oblivious address schedule, ordinary S contractions, flat observers.

Calling monitor functions does not influence any subsequent address.
The address generator itself never sees the term.
"""
from itertools import count, islice
from terms import S, app, G, normal, serial, preorder, rewrite
from monitor import GUARD, HDR, counter_check, stack_check, require

C = normal([0]*12)
H = app(S,S,S,C)
TAG = serial(H)+HDR
assert serial(C)==GUARD

def seed(i):
    """As in Window.send, then surround the trial by a tag and a closing field."""
    packet=app(S,C,normal(list(i)+[1]))
    send=app(S,S,app(S,packet),G)
    trial=app(H,send,C)
    p=app(S,app(S,app(S,trial)))
    return app(p,p,p)

def increments():
    # Only literal 1, 10, 100. No S data or program is available.
    yield from ('1','1','10','10','1','100')
    for k in count(3):
        for n in (k-2,k):
            for _ in range(n):
                yield '10'
            yield '1'
        yield '100'

def candidates():
    # j = binary leading 1 followed by the next shortlex word
    for j in count(1):
        yield bin(j)[3:]

def addresses():
    out=''
    for bits,advance in zip(candidates(),increments()):
        yield out
        yield out
        yield out
        # Trial T is at out + 00. send lies at its relative 01.
        gate=out+'0001'
        target=gate+'1'
        for bit,inside in zip(bits,increments()):
            yield target
            yield target
            yield target
            yield target+'001'
            if bit=='1':
                yield target+'00'
            target+=inside
        yield gate
        yield out+'0000'
        out+=advance

def isolate(tokens):
    """Single forward pass, fixed buffer. Stop after the active closing guard."""
    window=''
    for c in tokens:
        window=(window+c)[-len(TAG):]
        if window==TAG:
            break
    else: raise ValueError('no open trial')
    yield from HDR
    guards=0
    buf=''
    for c in tokens:
        buf+=c
        if buf==GUARD:
            guards+=1
            if guards==2: return
        if len(buf)==len(GUARD):
            yield buf[0]
            buf=buf[1:]
    raise ValueError('no closing guard')

def counter(program,t,q0=0):
    return counter_check(program,q0,isolate(preorder(t)))

def stack(machine,t):
    return stack_check(machine,isolate(preorder(t)))

def stream(i):
    t=seed(i)
    yield t
    for p in addresses():
        t=rewrite(t,p)
        yield t

def execute_counter(program,n,budget=500):
    # Never identify or search for a certificate in the caller.
    for j,t in enumerate(islice(stream([1]*n),budget+1)):
        val=counter(program,t)
        if val is not None: return j,val
    return None

if __name__=='__main__':
    doubling=[('dec',1,2,1),('inc',0,0),('dec',0,5,3),('inc',1,4),('inc',1,2),('halt',)]
    print('Double zero',execute_counter(doubling,0,100))
    print('Transfer zero',execute_counter([('dec',1,2,1),('inc',0,0),('dec',0,4,3),('inc',1,2),('halt',)],0,100))
