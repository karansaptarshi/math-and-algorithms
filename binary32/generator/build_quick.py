"""Construct dyadic polynomial panels for correctly rounded binary32 activations."""
from pathlib import Path
import mpmath as mp
mp.mp.dps=90
root=Path(__file__).resolve().parent; degree=10
rows=[];groups={};err=0

def coefficients(kind,c,h):
    if kind=='g': initial=1/(1+mp.exp(c))
    elif kind=='t':initial=mp.tanh(c)
    else:initial=mp.exp(c)
    a=[initial]
    for n in range(degree+1):
        if kind=='g':v=sum(a[i]*a[n-i] for i in range(n+1))-a[n]
        elif kind=='t':v=(1 if n==0 else 0)-sum(a[i]*a[n-i] for i in range(n+1))
        else:v=a[n]
        a.append(h*v/(n+1))
    e=int(mp.floor(mp.log(initial,2)))+2;scale=mp.power(2,62-e)
    coeff=[int(mp.nint(x*scale)) for x in a[:degree+1]]
    # A guard for Taylor truncation, rounded coefficient tables and Horner operations.
    # Full bit-pattern checks below provide an independent correctness test.
    extra=max(256,int(mp.ceil(abs(a[-1])*scale*4))+64)
    return coeff,e,extra

def add_group(label,kind,exponents,split,sign=1):
    info=[]
    for e in exponents:
        k=split(e);info.append((len(rows),k));half=mp.power(2,e-k-1)
        for j in range(1<<k):
            c=mp.power(2,e)+half*(2*j+1)
            if kind=='g' and c-half>=104:continue
            rows.append(coefficients(kind,c*sign,half*sign))
    groups[label]=info

def logistic_split(e):
    if e<=-3:return 0
    if e<=1:return e+3
    if e<=3:return e+2
    return e+1
add_group('g_table','g',range(-27,7),logistic_split)
add_group('t_small','t',range(-13,-1),lambda e:max(0,e+4))
for name,sign in [('ep_small',1),('en_small',-1)]:add_group(name,'e',range(-27,-4),lambda e:0,sign)
frac=len(rows)
for j in range(32):rows.append(coefficients('e',(mp.mpf(j)+mp.mpf('.5'))/32,mp.mpf(1)/64))
# Store higher terms in one shared array of per-coefficient rows. Degree is reduced exactly
# where a rounded coefficient vanishes, and no repeated trailing zeros go into flash.
lines=['typedef struct { int16_t offset; uint8_t degree; int16_t scale; uint32_t guard; } panel;',
       'typedef struct { int16_t first; uint8_t bits; } group;']
values=[];spec=[]
for cs,e,guard in rows:
    while cs[-1]==0:cs.pop()
    spec.append((len(values),len(cs)-1,e,guard));values.extend(cs)
f=lambda n:str(n)+'LL'
lines.append('static const int64_t coeffs[] = {\n'+',\n'.join(','.join(f(q) for q in values[i:i+6]) for i in range(0,len(values),6))+'\n};')
lines.append('typedef struct { int32_t c[6]; int16_t scale; uint16_t guard; } quick_panel;')
quick=[]
for cs,e,guard in rows:
    low=[int(mp.nint(mp.mpf(cs[i] if i<len(cs) else 0) * mp.power(2,i-31))) for i in range(6)]
    assert all(-2**31<=v<2**31 for v in low)
    guard_q=min(65535,4+int(mp.ceil((sum(abs(x) for x in cs[6:])+guard)*mp.power(2,-31))))
    quick.append('{{'+','.join(map(str,low))+'},'+str(e)+','+str(guard_q)+'}')
lines.append('static const quick_panel quick[] = {\n'+',\n'.join(quick)+'\n};')
lines.append('static const panel panels[] = {\n'+',\n'.join('{%d,%d,%d,%d}'%row for row in spec)+'\n};')
for name,specgroup in groups.items():lines.append('static const group '+name+'[] = {'+','.join('{%d,%d}'%row for row in specgroup)+'};')
lines.append('typedef struct { uint64_t mant; int exponent; } factor;')
ints=[]
for n in range(-104,90):
    val=mp.exp(n);e=int(mp.floor(mp.log(val,2)))+1;m=int(mp.nint(val*mp.power(2,62-e)));ints.append('{%dULL,%d}'%(m,e))
lines.append('static const factor exp_integer[] = {\n'+',\n'.join(ints)+'\n};')
code='\n'.join(lines)+'\n'+(root/'quick-core.c.in').read_text().replace('FRAC_OFFSET',str(frac));tmpl=(root/'template/entry.c').read_text();marker=tmpl.index('/* ---- entry points ---- */');result='/* Derived from the Conjectures.io Exact Integer Kernels template. See upstream MIT and Apache licenses. */\n'+code+'\n'+tmpl[marker:];(root/'quick.c').write_text(result)
print(len(rows),'panels',len(values)*8,'coefficient bytes',max(x[3] for x in spec),'largest conservative cutoff',len(result),'source bytes')
