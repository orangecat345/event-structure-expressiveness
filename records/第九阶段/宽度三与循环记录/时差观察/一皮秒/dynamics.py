"""Candidate executable model of two delayed input pulses and an observing sink.
All arguments are integer picoseconds. No trial identifiers or reference traces
are inputs. Delayed requests are clipped at the marker conjunction, and
pending transitions have a minimum survival time. Test this model per domain.
"""
from typing import NamedTuple
class Decision(NamedTuple):
    label:str
    wave:tuple
    segments:tuple
def evaluate(p,skew,w0,w1,x,change=-1):
    t=(-max(skew,0),min(skew,0));w=(w0,w1)
    paths=p['wires']
    marks=[s+u['marker']for s,u in zip(t,paths)]
    q=max(marks)
    parts=[]
    for i,r in enumerate(paths):
        a=t[i]+r['up'];b=t[i]+w[i]+r['down']
        if w[i]<r['minimum']or b<=q:continue
        begin=max(a,q)
        delay=r['opening']if a<q else r['rise']
        parts.append((begin,b,delay,r['fall']))
    pieces=[]
    for a,b,r,f in sorted(parts):
        if not pieces or a>pieces[-1][1]:
            pieces.append((a,b,r,f));continue
        lo,hi,up,down=pieces.pop()
        if lo==a:up=min(r,up)
        if b==hi:down=min(f,down)
        if b>hi:down=f
        pieces.append((lo,max(hi,b),up,down))
    wave=[]
    for a,b,r,f in pieces:
        if wave and a<wave[-1][1]:wave[-1]=(wave[-1][0],b+f)
        elif a+r<=b:wave.append((a+r,b+f))
    short=any(b-a<p['minimum_high']for a,b in wave)
    short|=any(q[0]-p0[1]<p['minimum_low']for p0,q in zip(wave,wave[1:]))
    wrong=False
    if change>=0 and wave:
        chk=p['capture'][x]
        short|=any(a-chk['setup']<change<a+chk['hold']for a,b in wave)
        wrong=change>=wave[-1][0]+chk['hold']
    label='M'if not wave else'?'if short else'2'if len(wave)==2 else'D'if wrong else'1'
    return Decision(label,tuple(wave),tuple(pieces))
