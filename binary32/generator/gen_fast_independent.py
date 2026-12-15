"""Combine independent representation-bit panels with the all-domain integer implementation."""
import argparse,json
from pathlib import Path
from bitcells import group
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('out')
parser.add_argument('--size',type=int,default=5)
parser.add_argument('--guard-window',type=int,default=4)
args=parser.parse_args()
base=(root/'v4.c').read_text()
specs={'th':(123,130,7),'ex':(123,129,6),'ep':(123,129,6),'sm':(123,130,5),'sp':(123,131,8)}
tables=[];insert={'tanh':[],'exp':[],'sigmoid':[]}
for fn,(lo,hi,g) in specs.items():
    mat,code,stats=group(fn,lo,hi,args.size,g,3,args.guard_window)
    tables.append(mat);code=code.replace('mulhs_r(', 'high32(')
    insert[{'th':'tanh','ep':'exp','ex':'exp','sp':'sigmoid','sm':'sigmoid'}[fn]].append(code)
    print(fn,stats,flush=True)
marker='uint32_t eik_sigmoid(uint32_t w){'
base=base.replace(marker,'\n'.join(tables)+'\n'+marker)
for fn,code in insert.items():
    tag=f'uint32_t eik_{fn}(uint32_t w){{'
    base=base.replace(tag,tag+'\n'+'\n'.join(code)+'\n')
(root/(args.out+'.c')).write_text(base)
