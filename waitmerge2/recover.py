"""Identify the behavior *after* obtaining regions from an anonymous matrix.
The input offered to kernel.py never contains names, syntax, labels or expected roles.
"""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import shutil
import sys
import subprocess
from common import HERE, need
from kernel import solve


def isolated(matrix):
    with TemporaryDirectory() as tmp:
        script=Path(tmp)/'core.py'
        shutil.copyfile(HERE/'kernel.py',script)
        proc=subprocess.run([sys.executable,'-I','-B',script.name],cwd=tmp,
                            input=json.dumps(matrix),capture_output=True,text=True,timeout=90)
        need(proc.returncode==0,proc.stderr)
        return json.loads(proc.stdout)


def unit(a,b,m):
    return tuple(int(i==a)-int(i==b) for i in range(m))


def powers(items):
    items=list(items)
    for j in range(len(items)+1):
        yield from map(frozenset,combinations(items,j))


def infer(g,k):
    m=len(g[0])
    roots={a for a,v in enumerate(g[0]) if v!=-1}
    rest=set(range(m))-roots
    need(len(roots)>=2 and len(rest)==2,'not a multi-input fork of arrivals with two remaining roles')
    arcs={}
    for i,d in enumerate(k['deltas']):
        need(d.count(1)==1 and d.count(-1)==1 and d.count(0)==m-2,'not an elementary interval')
        arcs[(d.index(1),d.index(-1))]=i
    internal=[(a,b) for a,b in arcs if {a,b}==rest]
    need(len(internal)==1,'no directed internal interval')
    f,b=internal[0]
    need(all((a,f) in arcs for a in roots),'a root is not an obligation at the common action')
    late={a for a in roots if (a,b) in arcs}
    early=roots-late
    need(set(arcs)=={(f,b)}|{(a,f) for a in roots}|{(a,b) for a in late},'extra intervals')
    labels={}
    for u,x in enumerate(k['codes']):
        s=frozenset(a for a in roots if (x>>arcs[a,f])&1)
        z=(x>>arcs[f,b])&1
        need((s,z) not in labels,'regions fail state separation')
        labels[s,z]=u
        for a in late:
            need(((x>>arcs[a,b])&1)==int(a in s)+z,'bad redundant region')
    need(set(labels)=={(s,0) for s in powers(roots)}|{(s,1) for s in powers(early)}
         and labels[frozenset(),0]==0,'state space mismatch')
    for (s,z),u in labels.items():
        expected=[-1]*m
        for a in (early if z else roots)-s:
            expected[a]=labels[s|{a},z]
        if z:
            expected[b]=labels[s,0]
        elif s==roots:
            expected[f]=labels[frozenset(),1]
        need(g[u]==expected,'step relation mismatch')
    return sorted(roots),f,b,sorted(early),arcs,labels


def lift(g,inputs,f,b,early):
    """Relax only the posting/acknowledgement boundary.
    Copy the subgraph reached by early actions from the reset target of b.
    Every copy has one b edge into its corresponding old state.
    """
    need(set(early)<=set(inputs),'unknown permission')
    result=deepcopy(g)
    bb=[u for u,row in enumerate(g) if row[b]>=0]
    need(len(bb)==1 and g[bb[0]][b]==0 and all(g[u][f] in (-1,bb[0]) for u in range(len(g))),
         'requires the original serial cut')
    copies={0:bb[0]}
    todo=[0]
    while todo:
        u=todo.pop()
        c=copies[u]
        result[c][b]=u
        for a in early:
            v=g[u][a]
            if v<0:
                continue
            if v not in copies:
                copies[v]=len(result)
                result.append([-1]*len(g[0]))
                todo.append(v)
            result[c][a]=copies[v]
    return result


def verify_bases(g,k,roles):
    t,f,b,early,arcs,labels=roles
    late=set(t)-set(early)
    normal={a:arcs[a,f] for a in t}
    postponed={a:arcs[a,b] for a in late}
    bases=set()
    for u in powers(late):
        base={arcs[f,b]}|{postponed[a] if a in u else normal[a] for a in t}
        bases.add(tuple(sorted(base)))
    for pivot in late:
        base=set(postponed.values())|{normal[a] for a in early}|{normal[pivot]}
        bases.add(tuple(sorted(base)))
    need(bases==set(map(tuple,k['smallest_bases'])),'minimum bases do not match the theorem')
    # Independently re-check all code and guard requirements without the solver.
    z=k['codes']
    for basis in bases:
        mask=sum(1<<i for i in basis)
        need(len(set(x&mask for x in z))==len(g),'state collision')
        for a in range(len(g[0])):
            ones=zeros=mask
            for u,row in enumerate(g):
                if row[a]>=0:
                    ones&=z[u]
                    zeros&=~z[u]
            need(all((z[u]&(ones|zeros)==ones)==(row[a]>=0) for u,row in enumerate(g)),
                 'guard certificate fails')
    # For every action, find a reachable slice with that action removed
    # containing > half the code space of a smallest binary realization.
    cuts=[]
    for a in range(len(g[0])):
        start=g[0][a] if a in t else labels[frozenset(),1] if a==f else 0
        seen={start}
        todo=[start]
        while todo:
            u=todo.pop()
            for i,v in enumerate(g[u]):
                if i!=a and v!=-1 and v not in seen:
                    seen.add(v)
                    todo.append(v)
        need(len(seen)>1<<len(t),'a private bit was not ruled out')
        cuts.append([start,len(seen)])
    return dict(bits=len(t)+1,intervals=len(arcs),bases=len(bases),private_bit_cuts=cuts)


def summary(g,k,detail=False):
    roles=infer(g,k)
    t,f,b,early,arcs,labels=roles
    n,h=len(t),len(early)
    c=verify_bases(g,k,roles)
    need(k['states']==2**n+2**h and k['edges']==n*2**(n-1)+1+2**h+h*2**max(0,h-1),
         'closed size formulas')
    need(all(x==y for a,d,x,y in k['square_counts']),'missing square')
    r=dict(inputs=t,post=f,release=b,early=early,states=len(g),edges=k['edges'],
           squares=sum(y for a,d,x,y in k['square_counts']),**c)
    if detail:
        r.update(graph=g,regions=k,
                 decode=[dict(arrived=sorted(s),busy=z) for u,(s,z) in sorted((u,key) for key,u in labels.items())])
    return r
