"""Lock a no-fit prediction from the pin inputs, before inspecting R06 refinement.
Predict the required FIFO label at each measured signed skew from -750 to 750.
For g>500 which lies beyond the scan, keep the final answer.
"""
from pathlib import Path
from bisect import bisect_right
import json,sys
import audit,readout as A
from readout import R,T,need,E
FILE=E/'pin_before_fifo.json'
def codes():
    _,t=A.stored('pin')
    cuts=audit.transitions(t)
    book={}
    for c in R.CORNERS:
        predictions=''
        for s in range(-750,751):
            g=max(0,abs(s)-T.REF[c])
            model=cuts[c]['gap1']['1'if s>=0 else'-1']
            j=bisect_right([x for x,y in model],g)-1
            predictions+=model[j][1]
        book[c]=predictions
    return R.pack(book)
if __name__=='__main__':
    x=codes()
    if '--write'in sys.argv:
        with FILE.open('xb')as f:f.write(x)
    need(x==FILE.read_bytes())
    print(R.digest(x))
