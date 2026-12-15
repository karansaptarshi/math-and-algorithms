"""Independent checks for the leaf-splitting reduction. Python 3.10+, stdlib.

Direct semantics and debt construction meet only at the final assertion.
The finite cut at depth b is encoded by '*'. A leaf is None.
"""
from functools import lru_cache
from itertools import product
from collections import defaultdict

S = None

@lru_cache(None)
def raw(t):
    if t is S: return 's'
    return '@' + raw(t[0]) + raw(t[1])

@lru_cache(None)
def cap(t,b):
    if b==0:return '*'
    if t is S:return 's'
    return '@' + cap(t[0],b-1) + cap(t[1],b-1)

@lru_cache(None)
def split(t):
    if t is S:return ((S,S),)
    l,r=t
    return tuple([(u,r) for u in split(l)] + [(l,u) for u in split(r)])

def direct(seed,b,steps):
    states={((),seed)}
    for _ in range(steps):
        states={(past+(cap(t,b),),u) for past,t in states for u in split(t)}
    return {(past,raw(t)) for past,t in states}

# Independent descendant generation with all Dyck balances frozen
# after the guessed final s. No zero branch in the free word loop.
@lru_cache(None)
def dyck(k):
    states={(0,0,'')}
    for _ in range(2*k):
        nxt=set()
        for debt,bal,w in states:
            if debt<k:nxt.add((debt+1,bal+1,w+'@'))
            if bal>=1:nxt.add((debt,bal-1,w+'s'))
        states=nxt
    return tuple(w+'s' for debt,bal,w in states if debt==k and bal==0)

@lru_cache(None)
def expand(t,k):
    if t is S:return dyck(k)
    return tuple('@'+l+r for j in range(k+1)
        for l in expand(t[0],j) for r in expand(t[1],k-j))

def below(seed,b,addr=''):
    if not b:
        yield addr,seed
    elif seed is not S:
        for i,x in enumerate(seed):
            yield from below(x,b-1,addr+str(i))

# Skeleton purely finite. Each boundary position is a distinct coordinate.
# Each '*' address now refers to a whole *unread* boundary-subtree debt.
def cuts(seed,b,steps):
    roots=dict(below(seed,b))
    def init(t,h,p):
        if not h:return ('*',p)
        if t is S:return S
        return ('@',init(t[0],h-1,p+'0'),init(t[1],h-1,p+'1'))
    def shell(t):
        if t is S:return 's'
        if t[0]=='*':return '*'
        return '@'+shell(t[1])+shell(t[2])
    def next_cut(t,h,p):
        if not h:
            yield t,p
        elif t is S:
            yield init((S,S),h,p),None
        else:
            for i in [0,1]:
                for z,d in next_cut(t[i+1],h-1,p+str(i)):
                    yield (('@',t[1],z) if i else ('@',z,t[2])),d
    def render(t,debt):
        if t is S:return ['s']
        if t[0]=='*':
            p=t[1]
            return expand(roots.get(p,S),debt.get(p,0))
        return ['@'+x+y for x in render(t[1],debt) for y in render(t[2],debt)]
    states={((),init(seed,b,''),())}
    for _ in range(steps):
        nextset=set()
        for past,t,d in states:
            for u,key in next_cut(t,b,''):
                D=dict(d)
                if key is not None:D[key]=D.get(key,0)+1
                nextset.add((past+(shell(t),),u,tuple(sorted(D.items()))))
        states=nextset
    return {(hist,s) for hist,t,d in states for s in render(t,dict(d))}

# All transitions are plain integer addition with nonnegativity. One distinguished
# vector additionally expects coordinate zero to be empty. One-hot control tokens
# and intermediate tokens prevent self-loops from escaping their source.
def compile_vas(edges):
    keys=['observer','debt','IN','OUT']
    for i,(p,guard,x,d,r) in enumerate(edges):
        for q in (p,r):
            if q not in keys:keys.append(q)
        keys.append(('mid',i))
    def vec(*pairs):
        v=[0]*len(keys)
        for k,n in pairs:v[keys.index(k)]+=n
        return tuple(v)
    actions=[vec(('IN',-1),('OUT',1))]
    for i,(p,guard,x,d,r) in enumerate(edges):
        token=('mid',i)
        if guard=='zero':
            actions.append(vec((p,-1),('IN',1),(token,1)))
            actions.append(vec((token,-1),('OUT',-1),('observer',x),('debt',d),(r,1)))
        else:
            g=int(guard=='positive')
            actions.append(vec((p,-1),('observer',-g),(token,1)))
            actions.append(vec((token,-1),('observer',x+g),('debt',d),(r,1)))
    return keys,vec,actions

def gadget_check():
    edges=[('a','zero',1,0,'b'),('a','zero',0,1,'a'),('a','positive',-1,1,'a'),
           ('a','any',0,-1,'b'),('b','any',1,0,'b'),('b','positive',0,-1,'c'),
           ('b','zero',0,0,'c'),('c','zero',0,-1,'b'),('c','positive',-1,0,'a')]
    keys,vec,actions=compile_vas(edges)
    checks=0
    for p,x,d in product('abc',range(5),range(4)):
        expect={vec((r,1),('observer',x+dx),('debt',d+dd))
             for q,g,dx,dd,r in edges if q==p and x+dx>=0 and d+dd>=0
             and (g=='any' or g==('zero' if x==0 else 'positive'))}
        now={vec((p,1),('observer',x),('debt',d))}
        got=set()
        for step in range(3):
            new=set()
            for cur in now:
                for a,v in enumerate(actions):
                    if not a and cur[0]!=0:continue
                    u=tuple(m+n for m,n in zip(cur,v))
                    if min(u)<0:continue
                    if any(u[keys.index(q)] for q in 'abc'):got.add(u)
                    else:new.add(u)
            now=new
        assert not now and got==expect,(p,x,d)
        checks+=1
    print('one-zero-vector gadget',checks,'control configurations,',len(actions),'vectors')

if __name__=='__main__':
    total=cases=0
    for seed in (S,(S,S),((S,S),S),(S,(S,S)),((S,S),(S,S))):
        for b in range(4):
            for n in range(7):
                expected=direct(seed,b,n)
                observed=cuts(seed,b,n)
                assert observed==expected,(seed,b,n,len(observed),len(expected))
                total+=len(expected)
                cases+=1
    print('cut agreement',cases,'parameter cases,',total,'distinct history/target pairs by case')
    # A guessed premature exit leaves positive credit at a final state.
    # This word would be a false positive for coverability.
    assert '@s' not in expand(None,1) and '@ss' in expand(None,1)
    print('coverability negative control: @s would leave a balance of one')
    gadget_check()
