"""Explicit negative control. Only rule is s → @ss at a named leaf.

The blind address generator deliberately writes *both* candidate copies.
This file is independent of the S rewrite implementation.
"""
from itertools import count

def addresses():
    n = 0
    for j in count(1):
        w = list(map(int, bin(j)[3:]))
        start = '1'*n
        for a in [7]+[x+1 for x in w]+[4]+[x+1 for x in w]+[5]:
            for k in range(a):
                yield '1'*n + '0'*k
            n += 1
        yield start + '0'*7
        yield start + '0'*8

def split(t, p):
    trail = []
    for d in p:
        if t is None:
            raise ValueError('invalid descent')
        i = int(d)
        trail.append((i,t[1-i]))
        t = t[i]
    if t is not None:
        raise ValueError('not a leaf')
    t = (None,None)
    for i,sibling in reversed(trail):
        t = (sibling,t) if i else (t,sibling)
    return t

def flat(t):
    todo = [t]
    while todo:
        a = todo.pop()
        if a is None:
            yield 's'
        else:
            yield '@'
            todo += [a[1],a[0]]

def observe(tokens):
    # Run length in 1..9. On these trees a run of @ tokens of
    # length a is always followed by at least a tokens s.
    run = phase = 0
    words = ['','']
    for token in tokens:
        if token=='@':
            run += 1
            assert run <= 9
        elif run:
            if run==8:
                assert phase==0
                phase = 1
            elif phase:
                if run==4 and phase==1:
                    phase=2
                elif run==5 and phase==2:
                    return tuple(words)
                elif run in [1,2]:
                    words[phase-1] += str(run-1)
                else:
                    raise ValueError('unreachable')
            run = 0
    return None

if __name__=='__main__':
    t = None
    found = 0
    for step,p in enumerate(addresses(),1):
        t = split(t,p)
        pair = observe(flat(t))
        if pair is not None:
            found += 1
            assert pair == (bin(found)[3:],)*2
            if found==48:
                print('Leaf split negative control',found,'doubles in',step,'snapshots.')
                break
