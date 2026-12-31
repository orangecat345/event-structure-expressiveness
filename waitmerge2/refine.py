"""Check the weak interface of a finite pulse/flag implementation model.
The output and data tables are measured by Icarus from the generated modules.
The transition model (including transport and the legal environment) is explicit.
It is not a Verilog semantics or a delay-insensitive implementation proof.
"""
from collections import deque, namedtuple
from itertools import product
from pathlib import Path
import json, subprocess, re
from common import HERE, write, need, digest, read_json

def sample(names, src):
    d=src/'truth'
    d.mkdir(parents=True,exist_ok=True)
    lines=[chr(96)+'timescale 1ps/1ps','module check;',
        'reg a,b,x,y,rst,ack,z0,z1; integer k;']
    for idx,name in enumerate(names):
        lines += [f'wire a{idx},b{idx},f{idx},o{idx};',
            f'wm_{name} c{idx}(a,x,a{idx},b,y,b{idx},rst,f{idx},o{idx},ack);']
    lines+=['initial begin','rst=1; ack=0; a=0; b=0; x=0; y=0; #5; rst=0; #5; rst=1; #5;']
    for idx,_ in enumerate(names):
        lines += [f'force c{idx}.q0=z0; force c{idx}.q1=z1;']
    lines += ['for(k=0;k<256;k=k+1) begin {z0,z1,a,b,x,y,rst,ack}=k; #5;']
    for idx,_ in enumerate(names):
        lines += [f'$display("OBS,{idx},%0d,%b%b%b%b%b",k,f{idx},o{idx},a{idx},b{idx},c{idx}.clear_n);']
    lines+=['end','$finish; end','endmodule']
    write(d/'readout.sv','\n'.join(lines))
    sources=[src/(n+'.v') for n in names]
    subprocess.run(['iverilog','-g2012','-s','check','-o','truth.vvp',str(HERE/'eda/sim.v'),
                    *map(str,sources),'readout.sv'],check=True,cwd=d)
    raw=subprocess.run(['vvp','truth.vvp'],cwd=d,check=True,capture_output=True,text=True).stdout
    write(d/'readout.log',raw)
    tables=[{} for _ in names]
    for s in raw.splitlines():
        if not s.startswith('OBS'):continue
        _,i,k,y=s.split(',')
        need(re.fullmatch('[01]{5}',y),'unknown value in readout')
        k=int(k)
        need(y[1:]==str((k>>3)&1)+str(k&1)*2+str(int((k&3)==2)),'data, ack or reset mismatch')
        tab=tables[int(i)]
        need(tab.setdefault(k>>4,int(y[0]))==int(y[0]),'unexpected payload or ack input')
    need(raw.count('OBS,')==256*len(names),'missing observations')
    return [''.join(str(tab[j]) for j in range(16)) for tab in tables]

# Lane state 0 unused, 1 high before local capture, 2 high after capture,
# 3 fallen after capture, 4 fallen without capture (negative control).
# 'sent' is the environment's record of an observable delivery, not a DUT bit.
# 'pipe' is a lossless transport of output edges, not a free implementation FIFO.
State=namedtuple('State','lanes data pipe o sent ack')
START=State((0,0),(-1,-1),(),0,False,False)

def transitions(s,table,wrong=False,early_fall=False):
    def level(ls):
        i,j=ls
        key=8*(i in (2,3))+4*(j in (2,3))+2*(i in (1,2))+(j in (1,2))
        return int(table[key])
    if s.ack:
        for i,p in enumerate(s.lanes):
            if p==3:
                ls=list(s.lanes);ls[i]=0
                yield None,'clear'+str(i),s._replace(lanes=tuple(ls))
        if s.lanes==(0,0):yield None,'ack_fall',START
        return
    def change(i,new,word=-1):
        ls,ws=list(s.lanes),list(s.data)
        ls[i]=new
        if word!=-1:ws[i]=word
        before,after=level(s.lanes),level(ls)
        pipe=s.pipe+((after,) if after!=before else ())
        return s._replace(lanes=tuple(ls),data=tuple(ws),pipe=pipe)
    for i,p in enumerate(s.lanes):
        if p==0:
            for word in (0,1):
                yield (i,word),'input',change(i,1,word)
        if p==1:
            yield None,'mark'+str(i),change(i,2)
            if early_fall:yield None,'lost'+str(i),change(i,4)
        if p==2:yield None,'fall'+str(i),change(i,3)
    if s.pipe:
        val=s.pipe[0]
        need(val!=s.o,'non-alternating channel')
        out=(2,s.data[1 if wrong else 0]) if val else None
        yield out,'output' if val else 'low',s._replace(pipe=s.pipe[1:],o=val,sent=s.sent or bool(val))
    # A single common ACK, after the high windows and only after delivery.
    if s.sent and s.lanes==(3,3) and not s.pipe and not s.o:
        yield (3,-1),'ack',s._replace(ack=True)

def spec_edges(spec,d):
    row,x,y=spec
    for i,v in enumerate(d['matrix'][row]):
        if v<0:continue
        if i in (0,1):
            for bit in (0,1):yield (i,bit),(v,bit,y) if i==0 else (v,x,bit)
        if i==2:
            bit=next(w for a,b,w in d['rows'] if a==x and b==y)
            yield (2,bit),(v,x,y)
        if i==3:yield (3,-1),(v,-1,-1)

def check(d,table,**opts):
    """Reachable matching pairs, not bounded word enumeration. Every hidden
    successor is checked at the same abstract state. Every specification edge
    must be available after some finite silent path from every related state."""
    root=(START,(0,-1,-1))
    queue=deque([root])
    refs={root:0}; parent={root:[]}; graph={}
    def bad(pair,reason):
        return dict(ok=False,reason=reason,prefix=parent[pair],state=pair[0]._asdict(),spec=pair[1])
    while queue:
        key=queue.popleft()
        state,abs_state=key
        graph[key]=[]
        enabled=dict(spec_edges(abs_state,d))
        for act,desc,dest in transitions(state,table,**opts):
            if act is not None and act not in enabled:
                return bad(key,'illegal visible step '+str(act))
            nxt=(dest,enabled[act] if act is not None else abs_state)
            graph[key].append((act,nxt))
            if nxt not in refs:
                refs[nxt]=len(refs);queue.append(nxt)
                parent[nxt]=parent[key]+[desc if act is None else list(act)]
    done={}
    def weak(key,stack):
        if key in done:return done[key]
        need(key not in stack,'silent divergence')
        acts=set()
        for a,k in graph[key]:
            if a is None:acts.update(weak(k,stack|{key}))
            else:acts.add(a)
        done[key]=acts
        return acts
    for key in graph:
        acts=weak(key,set())
        missing=set(dict(spec_edges(key[1],d)))-acts
        if missing:return bad(key,'missing visible steps '+str(sorted(missing)))
    return dict(ok=True,pairs=len(refs),physical_states=len({s for s,k in refs}),
                abstract_states=len({k for s,k in refs}),edges=sum(map(len,graph.values())),
                silent_edges=sum(a is None for edges in graph.values() for a,_ in edges),
                max_pending_edges=max(len(s.pipe) for s,k in refs),silent_cycle=False)

def main(src):
    a=json.loads((HERE/'model/roles.json').read_text(encoding='utf8'))
    d=a['projection']
    need(a['full']['inputs']==[0,1] and a['full']['post']==2 and a['full']['release']==3,'pin binding')
    variants=[p+str(i)+'d0' for p in ('aset','set') for i in range(4)]
    tabs=sample(variants,src)
    results={}
    for j,(name,tab) in enumerate(zip(variants,tabs)):
        need(tab==a['pulse']['functions'][j%4]['bits'],'RTL codegen mismatch')
        val=check(d,tab)
        need(val['ok'] and val['abstract_states']==13,(name,val))
        results[name]=dict(**val,table=tab,sha256=digest(src/(name+'.v')))
    faults=dict(swapped_output=check(d,tabs[0],wrong=True),lost_short_pulse=check(d,tabs[0],early_fall=True),
                ignore_J=check(d,''.join(str(int(a and c)) for a,b,c,e in product((0,1),repeat=4))),
                no_fall=check(d,''.join(str(int(a and b)) for a,b,c,e in product((0,1),repeat=4))))
    need(not any(q['ok'] for q in faults.values()),faults)
    answer=dict(code=results,mutations=faults,forced_rows=256*len(variants))
    need(json.loads(json.dumps(answer))==read_json('results/refinement.json'),'readout replay')
    print('readout rows',256*len(variants))
    print(*(results[n] for n in variants[:2]),sep='\n')
    print({n:r['reason'] for n,r in faults.items()})
