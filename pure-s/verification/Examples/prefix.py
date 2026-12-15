"""Monitor static-prefix variant on one ordinary snapshot, no history."""
from itertools import islice
from terms import app, S, normal, normal_field, preorder, rewrite
from monitor import channels, middle, HDR, require, blocks
from blind import isolate, seed, addresses

def orbit(i):
    t=app(S,normal(list(i)+[1]),seed([]))
    yield t
    for p in addresses():
        t=rewrite(t,'1'+p)
        yield t

def streams(tokens):
    it=iter(tokens)
    require(''.join(islice(it,3))==HDR)
    yield middle(it)
    readers=channels(isolate(it))
    yield next(readers)
    require(next(next(readers),None) is None)
    yield next(readers)

def counter_check(program,q0,tokens):
    try:
        readers=streams(tokens)
        value=0
        for b in next(readers):
            require(b==1)
            value+=1
        for side in (0,1):
            q=q0
            for b in next(readers):
                op=program[q]
                require(op[0]!='halt')
                own=op[1]==side
                if op[0]=='inc':
                    require(b==0)
                    if own:value+=1
                    q=op[2]
                else:
                    if own:
                        require(b==(value>0))
                        if b:value-=1
                    q=op[2+b]
            require(program[q][0]=='halt')
            if side==0:
                require(value==0)
                save=q
            else:require(save==q)
        return q,value
    except ValueError:return None

def stack_check(m,tokens,terminal=True):
    try:
        readers=streams(tokens)
        a=m['alphabet']
        d=a.bit_length()
        q=m['start']
        fifo=m['transitions']
        stack=[]
        for x in blocks(next(readers),d,a):
            require(x!=a)
            stack.append(x)
        require(len(stack)>0)
        out=[]
        phase=0
        for x in blocks(next(readers),d,a):
            if x==a:
                phase+=1
                require(phase<=2)
                if phase==1 and terminal:require(q==m['halt'])
                if phase==2:stack.append(a)
            elif phase==0:
                require(q!=m['halt'])
                q,z=fifo[q][x]
                stack.extend(z)
            elif phase==1:out.append(x)
            else:stack.append(x)
        require(phase==2)
        phase=0
        for x in blocks(next(readers),d,a):
            if x==a:
                phase+=1
                require(phase<=2)
                if phase==1:continue
            require(stack and stack.pop()==x)
        require(phase==2 and not stack)
        return q,out
    except ValueError:return None

if __name__=='__main__':
    cases=[([], [('halt',)],(0,0)),
           ([1], [('dec',0,1,2),('halt',),('inc',1,1)],(1,1)),
           ([1,1], [('dec',0,1,0),('halt',)],(1,0)),
           ([1], [('inc',1,0)],None)]
    for inp,ops,want in cases:
        found=None
        for j,t in enumerate(islice(orbit(inp),220)):
            val=counter_check(ops,0,preorder(t))
            if val is not None:
                assert found is None
                found=val
                print('Counter',j,inp,val)
        assert found==want
    m=dict(start=0,alphabet=1,halt=0,transitions=[[]])
    result=[(j,v) for j,t in enumerate(islice(orbit([0]),480))
            if (v:=stack_check(m,preorder(t)))]
    print('Stack',result)
    assert result==[(475,(0,[0]))]
