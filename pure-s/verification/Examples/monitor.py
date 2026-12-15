"""Deterministic verifiers over one unframed @s stream.

The caller invokes them on the first head event only. Neither detector
uses tree navigation. They can consume an iterator that cannot be rewound.
Python lists represent a stack and a write-only output sink in stack_check.
"""
from itertools import islice
from terms import normal_field, TOK0, TOK1
HDR='@@s'
GUARD='@s'*12+'s'
END=HDR+HDR+GUARD
LOOK=max(len(TOK0),len(TOK1))

def require(ok):
    if not ok: raise ValueError('rejected')

def checked(chars):
    window=''
    seen=False
    for c in chars:
        require(c=='@' or c=='s')
        window=(window+c)[-len(GUARD):]
        if window==GUARD:
            require(not seen)
            seen=True
        yield c
    require(seen)

def left(it):
    buf=''
    for c in it:
        buf+=c
        if buf==END:return
        if len(buf)==len(END):
            yield buf[0]
            buf=buf[1:]
    raise ValueError('no marker')

def scan(chars):
    # Start positions count, with a one-token stride.
    it=iter(chars)
    buf=''.join(islice(it,LOOK))
    while buf:
        if buf.startswith(TOK0):yield 0
        elif buf.startswith(TOK1):yield 1
        buf=buf[1:]+next(it,'')

def middle(it):
    prev=None
    for bit in normal_field(it):
        if prev is not None:yield prev
        prev=bit
    require(prev==1)

def channels(chars):
    it=checked(chars)
    require(''.join(islice(it,len(HDR)))==HDR)
    yield scan(left(it))
    yield middle(it)
    yield scan(it)

def blocks(bits,d,sep):
    k=v=0
    for b in bits:
        k+=1
        v=2*v+b
        if k==d:
            require(v<=sep)
            yield v
            k=v=0
    require(k==0)

def stack_check(machine,chars):
    """Return (q, output) or None. Sink is never inspected during checking."""
    try:
        sep=machine['alphabet']
        d=sep.bit_length()
        readers=channels(chars)
        stack=[]
        sink=[]
        state=machine['start']
        phase=0
        for x in blocks(next(readers),d,sep):
            if x==sep:
                phase+=1
                require(phase<=2)
                if phase==2:stack.append(sep)
            else:
                stack.append(x)
                if phase==1:sink.append(x)
        require(phase==2)
        # The only turn. From here on, solely pop.
        def pop(x):
            require(bool(stack) and stack.pop()==x)
        for x in blocks(next(readers),d,sep):
            require(x!=sep)
            pop(x)
        phase=0
        for x in blocks(next(readers),d,sep):
            if x==sep:
                phase+=1
                require(phase<=2)
                if phase==1:require(state==machine['halt'])
                if phase==2:pop(sep)
            elif phase==0:
                require(state!=machine['halt'])
                state,ys=machine['transitions'][state][x]
                for y in ys:pop(y)
            elif phase==2:pop(x)
        require(phase==2 and not stack)
        return state,sink
    except ValueError:
        return None

def counter_check(program,q0,chars):
    """Inc needs bit 0. Dec uses bit 0 for zero, 1 for positive.
    A single nonnegative integer, updated by at most one per bit."""
    try:
        readers=channels(chars)
        value=0
        endstate=None
        for side in (0,1):
            if side:
                for bit in next(readers):
                    require(bit==1)
                    value+=1
            q=q0
            for b in next(readers):
                instruction=program[q]
                require(instruction[0]!='halt')
                own=instruction[1]==side
                if instruction[0]=='inc':
                    require(b==0)
                    if own:value+=1
                    q=instruction[2]
                else:
                    if own:
                        require(b==(value>0))
                        if b:value-=1
                    q=instruction[2+b]
            require(program[q][0]=='halt')
            if not side:
                require(value==0)
                endstate=q
            else:require(q==endstate)
        return q,value
    except ValueError:
        return None
