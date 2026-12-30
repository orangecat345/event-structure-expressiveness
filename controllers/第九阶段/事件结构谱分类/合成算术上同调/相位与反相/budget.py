"""From an anonymous, complete two-post prefix to the nondominated polarities.
Only use the specialized search once a signed graph is recovered and validated.
"""
from argparse import ArgumentParser
from pathlib import Path
import sys,json
from itertools import combinations
from phasecut import fan,bill,need
import prefix,pareto,cubic

def interface(g):
    names,E=prefix.recover(g)
    past,groups=prefix.horizon.causal(g)
    act={v:j for j,L in groups.items()for v in L}
    first={v for v,S in past.items()if not S}
    mid=[v for v,S in past.items()if S==first]
    need(len(mid)==1,'not a single post')
    T=sorted(act[v]for v in first);F=act[mid[0]]
    B=sorted(set(names)-{*T,F})
    need(T and B and len(T)==len(set(T))and F not in T and
         all(len(groups[x])==2 for x in T+[F])and
         all(len(groups[x])==1 for x in B),'not the expected occurrence counts')
    D=first|set(mid)
    need(past[groups[F][1]]==set(past)-{groups[F][1]},'not a complete observation')
    need(all(past[groups[b][0]]==D for b in B),'not independent returns')
    waits=[past[groups[i][1]]-D for i in T]
    need(all(past[groups[i][1]]==D|w and w<={groups[j][0]for j in B}
             for i,w in zip(T,waits)),'not a re-registration')
    R=[sum(1<<i for i,L in enumerate(waits)if groups[b][0] in L)for b in B]
    n=len(T);a=T+[F]+B
    order=[a.index(j)for j in names]
    need(sorted((order[i],order[j],s)for i,j,s in E)==sorted(fan(n,R)[1]),'different covers')
    return names,E,T,F,B,R,order

def report(g,cap=None):
    names,E,T,F,B,R,order=interface(g)
    n=len(T);a=pareto.report(n,R,cap)
    rows=[]
    for D in a['frontier']:
        x=[D['phase'][i]for i in order]
        z=bill(E,x,[1]*len(E),[0]*len(x))
        need((z['pins'],z['sources'])==(D['pins'],D['sources']),'phase check')
        rows.append(dict(pins=z['pins'],sources=z['sources'],ratio=D['ratio'],
            reset_high=[names[i]for i,v in enumerate(x)if v],
            supply_negative=[names[i]for i in z['rails']],
            negative_inputs=[[names[E[k][0]],names[E[k][1]]]for k in z['negative']]))
    witness=next((r for r in rows if r['sources']<=cap),None)if cap is not None else None
    out=dict(events=sum(len(z)for z in prefix.horizon.causal(g)[1].values()),
        registers=T,post=F,returns=B,supports=R,reads=len(E)+len(names),
        method=a['method'],frontier=rows,source_cap=cap,choice=witness)
    if n>=4 and all(k.bit_count()==2 for k in R):
        pairs=[tuple(i for i in range(n)if x>>i&1)for x in R]
        if (len(set(pairs))==len(R) and all(sum(i in t for t in pairs)==3 for i in range(n))
                and cubic.connected(n,pairs)):
            w=cubic.read(g)['wait']
            q=cubic.clip(n,[2*y-3*i for i,y in enumerate(w)])
            need(list(cubic.front(n,q))==[(v['pins'],v['sources'])for v in rows],'geometry')
            out.update(earliest_returns=w,clipped_boundary=q)
    return out

if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('file',type=Path,nargs='?',default=prefix.DEFAULT)
    cli.add_argument('--max-sources',type=int)
    args=cli.parse_args()
    print(json.dumps(report(json.loads(args.file.read_text(encoding='utf-8-sig')),
                            args.max_sources),indent=2))
