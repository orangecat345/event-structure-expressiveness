"""Common-grid stress matrix for the R04 pins. One design-independent grid.
The focus set independently repeats all frequency extremes and simultaneous
requests at four selected widths under a fixed data word.
"""
from itertools import product
from pathlib import Path
from hashlib import sha256
import json,sys
HERE=Path(__file__).resolve().parent
DST=HERE/'matrix.steps.sv'
LOCK=HERE/'evidence'/'grid.json'
WIDTH=(120,121,127,128,160,180,181,250,500,2000)
DELTA=(-1,0,20,40,44,45,46,60,64,70,71,72,73,74,75,80,120,200,290,292,293,294,380,382,383)
POS=(1,64,120,128,160,180,181,200,250,300,500,750,10000)
SKEW=tuple(sorted([0]+list(POS)+[-s for s in POS]))
CHECK=(120,121,128,181)
TIMES=(-10000,-750,-1,0,1,750,10000)
def rows(focus=False):
    return product(CHECK if focus else WIDTH,DELTA,TIMES if focus else SKEW,(1,)if focus else range(4))
def branch(name,vals,outvar,level):
    p='   '+'  '*level
    v=[p+f'for({name}=0;{name}<{len(vals)};{name}={name}+1) begin',p+f'  case ({name})']
    v+=[p+f'    {i}: {outvar}={a};'for i,a in enumerate(vals)]
    return v+[p+'  endcase']
def make():
    z=['   end else if($test$plusargs("grid1") || $test$plusargs("focus1")) begin : common_grid',
       '     integer mw,md,ms,wb,dt,sk,go;']
    z+=branch('mw',WIDTH,'wb',1)+branch('md',DELTA,'dt',2)+branch('ms',SKEW,'sk',3)
    chosen=lambda v,ls:' || '.join(v+'=='+str(x)for x in ls)
    z+=['           go=$test$plusargs("grid1") || (('+chosen('wb',CHECK)+') &&',
        '             ('+chosen('sk',TIMES)+'));',
        '           if(go) for(i=0;i<4;i=i+1) if($test$plusargs("grid1") || i==1) begin',
        '             if(dt<0) tx(7,sk,wb,wb,0,i[0],i[1]);',
        '             else tx(6,sk,wb,wb,(sk<0 ? -sk : sk)+dt,i[0],i[1]);',
        '           end','         end','       end','     end']
    return ('\n'.join(z)+'\n').encode()
def document():
    b=make()
    obj=dict(width=WIDTH,change_after_last_request=DELTA,skew=SKEW,bit_pairs=['00','10','01','11'],
      stable=-1,coincident_flip=0,all=len(list(rows())),wave=len(list(rows(True))),wave_bits='10',wave_width=CHECK,wave_skew=TIMES,
      gates=dict(angles=4,source='R04',designs=['raw','buf','phase','set0d0','set3d0','sete0p2','sete0p3','sete6p2']),
      test='all four corners, all listed skews, widths at least p, listed changes in [-1,d] counted including stable',
      admissible='zero bad, no per-instance timing violation',
      compare='minimize standalone area at fixed contract; compare FIFO fire separately under R06; no continuous interpolation',
      stimulus_sha256=sha256(b).hexdigest())
    return (json.dumps(obj,sort_keys=True,indent=2)+'\n').encode()
if __name__=='__main__':
    b=make();d=document()
    if '--write'in sys.argv:
        if DST.exists():assert DST.read_bytes()==b
        else:DST.write_bytes(b)
        if LOCK.exists():assert LOCK.read_bytes()==d
        else:LOCK.write_bytes(d)
    assert DST.read_bytes()==b and LOCK.read_bytes()==d
    print(sha256(d).hexdigest(),len(list(rows())),len(list(rows(True))))
