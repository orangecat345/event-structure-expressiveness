"""Generate only new stimulus branches for the immutable R04 testbench."""
from pathlib import Path
import json,sys
from margins import C,FILE,COMMON
from meter import need
DST=FILE.parent.parent/'match.steps.sv'
def make():
    src=json.loads(FILE.read_bytes())
    z=[
    '   end else if($test$plusargs("match1") || $test$plusargs("width1") ||',
    '       $test$plusargs("data1") || $test$plusargs("joint1") || $test$plusargs("focus1")) begin : match_profile',
    '     integer a0, a1, shift1, p0, xlate, cj;',
    '     a0=292; a1=292; shift1=0; p0=200; xlate=0; cj=0;']
    # The RTL control uses reference corner 0; no physical statement about this calibration.
    for c,corner in enumerate(C):
        z.append(f'     if($test$plusargs("profile={corner}")) cj={c};')
    z.append('     case (cj)')
    for c,corner in enumerate(C):
        z.append(f'       {c}: case(ID)')
        for i in COMMON:
            e=src[str(i)][corner]
            a,b,h=e['binding']
            p=e['pulse'];d=e['data']
            need(0<p<=500 and 0<=d<=1200 and -1<=h<=1)
            z.append(f'         {i}: begin a0={a}; a1={b}; shift1={h}; p0={p}; xlate={d}; end')
        z+=['         default: begin end','       endcase']
    z+=['     endcase',
       '     for(j=-750;j<=750;j=j+1) begin',
       '       if($test$plusargs("focus1")) begin',
       '         tx(7,j+shift1,a0,a1,0,0,1);',
       '         tx(6,j,p0,p0,(j<0 ? -j : j)+xlate,1,0);',
       '       end else begin',
       '         for(i=0;i<4;i=i+1) begin',
       '           if($test$plusargs("match1")) tx(7,j+shift1,a0,a1,0,i[0],i[1]);',
       '           else if($test$plusargs("width1")) tx(7,j,p0,p0,0,i[0],i[1]);',
       '           else if($test$plusargs("data1")) tx(6,j,2000,2000,(j<0 ? -j : j)+xlate,i[0],i[1]);',
       '           else tx(6,j,p0,p0,(j<0 ? -j : j)+xlate,i[0],i[1]);',
       '         end',
       '       end',
       '     end']
    return ('\n'.join(z)+'\n').encode()
if __name__=='__main__':
    b=make()
    if '--write'in sys.argv:DST.write_bytes(b)
    need(DST.read_bytes()==b)
