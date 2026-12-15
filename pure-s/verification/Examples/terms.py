"""Pure S, marker generation, and one-pass two-track observation.

The only executable rewrite is contract(t). A path contains a 0 per left
descent and a 1 per right descent. The fixed observers run on two disjoint
subtrees of the first head-normal result, not on its subsequent descendants.
"""
import itertools

S=None

def app(a,*args):
    for b in args:
        a=(a,b)
    return a


def redex(t):
    return t is not S and t[0] is not S and t[0][0] is not S and t[0][0][0] is S


def contract(t):
    if not redex(t):
        raise ValueError('not a redex')
    (( (_,a),b),c) = t
    return ((a,c),(b,c))


def at(t,path):
    for d in path:
        if t is S or d not in '01':
            raise ValueError('invalid address')
        t=t[int(d)]
    return t


def rewrite(t,path):
    stack=[]
    for d in path:
        if t is S or d not in '01':
            raise ValueError('invalid address')
        side=int(d)
        stack.append((side,t[1-side]))
        t=t[side]
    t=contract(t)
    for side,sibling in reversed(stack):
        t=(sibling,t) if side else (t,sibling)
    return t


def preorder(t):
    stack=[t]
    while stack:
        x=stack.pop()
        if x is S:
            yield 's'
        else:
            yield '@'
            stack.extend(reversed(x))


def serial(t):
    return ''.join(preorder(t))


def addresses(t,match):
    todo=[('',t)]
    while todo:
        path,u=todo.pop()
        if match(u):
            yield path
        if u is not S:
            todo.append((path+'1',u[1]))
            todo.append((path+'0',u[0]))


W=app(S,S,S,S)
X=app(S,S,S,W)
ZERO=app(S,S,S,contract(W))
ONE=contract(ZERO)
P=app(S,app(S,app(S,X)))
G=app(P,P,P)
TOK0,TOK1=serial(ZERO),serial(ONE)


def projection(tokens):
    """A fixed finite-state marker filter, reading one token at a time."""
    suffix=''
    for c in tokens:
        suffix=(suffix+c)[-len(TOK1):]
        if suffix.endswith(TOK0):
            yield 0
        elif suffix.endswith(TOK1):
            yield 1


def normal(bits):
    t=S
    for b in reversed(list(bits)):
        if b not in (0,1):
            raise ValueError('not a bit')
        t=app(S,t) if not b else app(S,app(S,S),t)
    return t


def normal_field(tokens):
    """Consume one field. Decode the prefix codes s for empty, @s for 0 and @@s@ss for 1."""
    it=iter(tokens)
    while True:
        c=next(it,None)
        if c=='s':return
        if c!='@':raise ValueError('bad input tag')
        v=next(it,None)
        if v=='s':
            yield 0
        elif v=='@' and ''.join(itertools.islice(it,4))=='s@ss':
            yield 1
        else:
            raise ValueError('bad list cell')


def generate(bits):
    """Construct a witness using S steps only, given any prescribed bits.

    This supplies positive examples. The theorem quantifies over ALL orders.
    """
    bits=list(bits)
    if not all(b in (0,1) for b in bits):
        raise ValueError('invalid bit')
    term=G
    steps=[]
    focus=''
    while True:
        slots=list(addresses(term,lambda t:t==X))
        if len(slots)>=len(bits):break
        for _ in range(3):
            term=rewrite(term,focus)
            steps.append(focus)
        focus+='1'
        u=at(term,focus)
        while u[0][0]!=P:
            focus+='0'
            u=u[0]
    for bit,path in zip(bits,slots):
        term=rewrite(term,path+'1')
        steps.append(path+'1')
        if bit:
            term=rewrite(term,path)
            steps.append(path)
    if list(projection(preorder(term)))!=bits:
        raise RuntimeError('witness did not print the required bits')
    return term,steps


