"""Generate integer polynomial panels and the optional exhaustively identified rounding corrections."""
from pathlib import Path
import argparse,json
import mpmath as mp
root=Path(__file__).resolve().parent
# Reuse solely the panel definitions and exact high-precision coefficients.
setup=(root/'build_quick.py').read_text().split("lines=['typedef struct")[0]

setup=setup.replace("range(-27,-4),lambda e:0,sign)", "range(-27,3),lambda e:max(0,e+2),sign)")
setup=setup.replace('def add_group', (root/'cheb_method.py.in').read_text()+'\ndef add_group')
exec(setup,globals()); mp.mp.dps=90
args=argparse.ArgumentParser();args.add_argument('--exceptions',type=Path);args.add_argument('--out',default='direct');args=args.parse_args()
lines=['typedef struct { int64_t a,b,c; int32_t d,f,h,j,k; int16_t exponent; uint8_t extra; uint32_t guard; } sheet;', 'typedef struct { uint16_t first; uint8_t bits; } group;']
compiled=[]
for cs,e,g in rows:
    def integer(i,extra):return int(mp.nint(mp.mpf(cs[i] if i<len(cs) else 0)*mp.power(2,i-31+extra)))
    extra=next(q for q in range(18,0,-1) if max(abs(integer(i,q)) for i in range(3,8))<2**30)
    vals=[integer(i,extra+6 if i<3 else extra) for i in range(8)];guard=38+int(mp.ceil((sum(abs(x) for x in cs[8:])+g)*mp.power(2,-31+extra+6)));extra+=6
    compiled.append('{'+','.join([*(str(q)+'LL' for q in vals[:3]),*map(str,vals[3:]),str(e),str(extra),str(guard)])+'}')
lines.append('static const sheet tables[] = {\n'+',\n'.join(compiled)+'\n};')
for name,group in groups.items():lines.append('static const group '+name+'[] = {'+','.join('{%d,%d}'%x for x in group)+'};')
# A 46-bit mantissa gives a sub-ulp error bound on every exp-panel product.
ints=[]
for n in range(-104,90):
    y=mp.exp(n);e=int(mp.floor(mp.log(y,2)))+1;m=int(mp.nint(y*mp.power(2,46-e)));ints.append('{%dULL,%d}'%(m,e))
lines.append('typedef struct {uint64_t scale; int exponent;} factor;\nstatic const factor whole[] = {\n'+',\n'.join(ints)+'\n};')
corrections={'sigmoid':[],'tanh':[],'exp':[]}
if args.exceptions:corrections.update(json.loads(args.exceptions.read_text())['exceptions'])
for name,exceptions in corrections.items():
    # Every stored word is discovered by scanning the mathematical function's domain.
    # Store one correction sign bit per word, plus its sorted input key.
    exceptions=sorted(exceptions);keys=[q[0] for q in exceptions];deltas=[q[1] for q in exceptions];assert all(abs(d)==1 for d in deltas)
    bits=[sum(int(d>0)<<j for j,d in enumerate(deltas[i:i+32])) for i in range(0,len(deltas),32)]
    lines.append('static const uint32_t key_'+name+'[] = {'+','.join(hex(q)+'U' for q in (keys or [0]))+'};')
    lines.append('static const uint32_t dir_'+name+'[] = {'+','.join(hex(q)+'U' for q in (bits or [0]))+'};')
    lines.append('#define N_'+name+' '+str(len(keys))+'U')
source='\n'.join(lines)+'\n'+(root/'v4.in').read_text().replace('FRAC_OFFSET',str(frac));(root/(args.out+'.c')).write_text(source);print(len(rows),'polynomial panels;',len(source),'source bytes')
