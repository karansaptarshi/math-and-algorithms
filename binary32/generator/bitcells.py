"""Fit raw binary32 result-bit increments in smooth binade intervals.

The polynomial is evaluated only away from an uncertainty window. Every other
word goes to the compact correctly rounded implementation. The complete
binary32 digest test is the final check on any empirically fitted bound.
"""
import argparse
import json
import math
import re
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent

def raw_real(y):
    frac, e = np.frexp(y)
    return (e + 125.0 + 2*frac)*2**23

def panel(fn, base, idx, nbits, guard, degree, limit):
    span = 1 << (23-nbits)
    origin = base + idx * span
    # z is the signed high product's fraction, measured in units of 2^32.
    odd = idx & 1
    def val(u):
        x = (1.0+(origin % 2**23 + span*u)/2**23)*2.0**((base >> 23)-127)
        if fn == 'th': return (origin+span*u - raw_real(np.tanh(x))) * 2**guard
        if fn == 'ex': return (0x3f800000 - raw_real(np.exp(-x))) * 2**guard
        if fn == 'ep': return (raw_real(np.exp(x)) - 0x3f800000) * 2**guard
        if fn == 'sm': return (0x3f000000 - raw_real(1/(1+np.exp(x)))) * 2**guard
        return (raw_real(1/(1+np.exp(-x))) - 0x3f000000) * 2**guard
    u = .5 * (1+np.cos(np.pi*(np.arange(degree+1)+.5)/(degree+1)))
    c = np.rint(np.polynomial.polynomial.polyfit((u-odd)*.5, val(u), degree)).astype('int64')
    if np.abs(c[1:]).max() > 2**31-1:return None
    raw = np.unique(np.rint(np.linspace(0,span-1,1025)).astype('int64'))
    u = raw/span
    z = (raw - odd*span) << (31 - (23-nbits))
    v = np.full_like(z,c[-1])
    for ck in reversed(c[:-1]):v = ck+((z*v)>>32)
    err = val(u)-v
    c[0] += int(np.rint(.5*(err.min()+err.max())))
    if .5*(err.max()-err.min())+1.05>limit:return None
    c[0] += 2**(guard-1)+limit
    return c.tolist()

def group(fn, lo, hi, nbits, guard, degree, limit):
    rows=[]; active=0
    for e in range(lo,hi):
        for j in range(2**nbits):
            c=panel(fn, e<<23, j, nbits, guard, degree, limit)
            active+=c is not None
            rows.append(c or [0]*(degree+1))
    typ='bitcell_'+fn; tab='bit_table_'+fn
    fields=','.join('c'+str(i) for i in range(1,degree+1))
    chars=[f'struct {typ} {{ uint32_t c0; int32_t {fields}; }};',f'static const struct {typ} {tab}[] = {{']
    chars += ['{'+str(c[0]%(2**32))+'u,'+','.join(str(v) for v in c[1:])+'},' for c in rows]
    chars+=['};']
    shift=23-nbits; sign=0 if fn in ('th','sp','ep') else 0x80000000
    low=(lo<<23)+sign;high=(hi<<23)+sign
    word='(w & 0x7fffffffu)' if fn=='th' else 'w'
    ret={'ex':'0x3f800000u - ', 'ep':'0x3f800000u + ', 'sm':'0x3f000000u - ', 'sp':'0x3f000000u + ', 'th':'w - '}[fn]
    code=[f'uint32_t word_{fn} = {word};',
          f'if (word_{fn}-{low}u < {high-low}u) {{',
          f'  const struct {typ} *cell = &{tab}[(word_{fn}-{low}u)>>{shift}];',
          f'  int32_t offset = (int32_t)(w << {31-shift});',
          f'  int32_t d = cell->c{degree};']
    for i in reversed(range(1,degree)):code.append(f'  d = cell->c{i} + mulhs_r(d, offset);')
    boundary=2*limit
    valid=(f'(v & {2**guard-boundary}u)' if boundary & (boundary-1)==0
           else f'((v & {2**guard-1}u) >= {boundary}u)')
    code.extend(['  uint32_t v = cell->c0 + (uint32_t)mulhs_r(d, offset);',
                 f'  if ({valid}) return {ret}(v >> {guard});','}'])
    return '\n'.join(chars),'\n'.join(code),{'cells':len(rows),'active':active}

