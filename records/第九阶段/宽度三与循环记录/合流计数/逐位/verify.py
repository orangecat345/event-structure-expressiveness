"""Verify bit cells and the finite state frontiers. Quick: arithmetic
and small enumerations. Default: C++ exclusions and Lean. Deep adds
further independent Python runs. No simulation of a physical circuit.
"""
from pathlib import Path
import argparse,os,sys,re,subprocess,hashlib,json,time
import binary,exact,profiles,two,stars,loss,fan,audit,brute,atlas,unions
from binary import need,selected
from itertools import product,combinations
BASE=Path(__file__).resolve().parent
E=BASE/'evidence'
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    return {Path(os.path.relpath(p,BASE)).as_posix():sha(p)
            for p in sorted(BASE.iterdir())+[BASE.parent/'join.py']
            if p.suffix in ('.py','.cpp','.lean')}
def encode(d):
    return json.dumps(json.loads(json.dumps(d)),sort_keys=True,ensure_ascii=False,indent=1).encode()+b'\n'
def formal(name,expected):
    default=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/'lean.exe'
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(default)if default.exists()else'lean'))
    f=BASE/name
    raw=f.read_text('utf8')
    need(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b',raw))
    a=subprocess.run([cmd,f.name],cwd=BASE,capture_output=True,encoding='utf8',timeout=180)
    need(a.returncode==0 and not a.stderr,a.stdout[-600:],a.stderr[-300:])
    v=[]
    for line in a.stdout.splitlines():
        g=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        need(g,line)
        dep=g[2].split(', ')if g[2]else[]
        need(set(dep)<={'propext','Quot.sound','Classical.choice'})
        v.append([g[1],dep])
    need(len(v)==raw.count('#print axioms')==expected)
    return v
def check_cells():
    case=[]
    for n in range(1,8):
        x=binary.local(n)
        need(x.get('zero')==2**n and x.get('single')==2*n)
        for name in ('xor','or'):need(x.get(name,0)==2**n-1-n)
        case.append(x)
    samples=[]
    for n in range(1,11):
        for w in sorted({1,2,3,4,n}):
            for b in (True,False):samples.append(binary.replay(n,w,b))
    return dict(cases=case,examples=samples)
def check_masks():
    # Representative criterion compared to two independently constructed
    # observations. On n<=3 take every subset of nonconstant local bits.
    stats=[]
    for n in range(1,4):
        size=1<<n;top=size-1;v=0
        gates=[(op,m)for m in range(1,size)for op in (('x',)if m.bit_count()<2 else('x','o'))]
        for s in range(1<<len(gates)):
            rows=[gates[j]for j in selected(s)]
            x=[m for o,m in rows if o=='x'];h=[m for o,m in rows if o=='o']
            z=[binary.code(rows,i)for i in range(size)]
            ker=[k for k in profiles.kernel(n,x)if k]
            for lamp in (True,False):
                bases=[0]if lamp else [1<<i for i in range(n)]
                direct=all(z[top^b]!=z[top^b^t]for b in bases
                           for t in range(1,size)if not b&t)
                test=all(any(m&(k|b)==m for m in h)for k in ker for b in bases if not k&b)
                def reps(b):
                    a=[list(selected(m&~b))for m in h]
                    for r in product(*a):
                        cover=b|sum(1<<j for j in set(r))
                        if any(not cover&k for k in ker):return False
                    return True
                agree=all(reps(b)for b in bases)
                need(direct==test==agree)
                v+=1
        stats.append([n,v])
    return stats
def check_fan():
    out=[]
    for n in range(1,10):
        for lamp in (False,True):
            for w in (2,3,4):
                out.append([n,w,lamp,fan.frontier(n,w,lamp)])
    need([(e['K'],e['W'],e['D'])for e in fan.frontier(9,4,False)][:2]==[(146,20,4),(146,21,3)])
    need([e['K']for e in fan.frontier(6,3,True)]==[25,27,36,48,64])
    return dict(points=out,peak=fan.check_peak(200))
def starsmall():
    return dict(prices=stars.costs(),local=stars.exercise(),
       populations=[stars.census(n)for n in range(1,6)],
       merges=[loss.local_test(n)for n in range(1,6)],
       price=loss.arithmetic(),upper=loss.build(),adaptive=unions.verify())
def formal_check():
    return [formal(name+'.lean',k)for name,k in [('Bits',7),('Stars',10),('Loss',7)]]
def forms():
    return dict(test=[two.test(n)for n in range(3,11)],sweep=two.sweep(100))
def small():
    counts=[]
    for n in range(1,7):
        for w in sorted(set([n,min(2,n),min(n,3)])):
            a=profiles.match(n,w,True)
            b=profiles.match(n,w)
            need(a==b);counts.append([n,w,*a])
    return dict(orbits=counts,checks=atlas.python_checks(),networks=[
         audit.populations(n,d)for n in range(1,5)for d in (None,2)])
def references():
    expected={}
    for n in range(1,10):
        m=profiles.catalogue(n)
        expected[n]=[len(m),sum(x[2]for x in m)]
    return dict(rows=atlas.catalogue_rows(10),plan=atlas.check_covered(10),dimensions=expected)
def controls():
    out=[]
    for n in (3,4,5,6,7):
        rows=two.build(two.sizes(n,3))
        for j in range(len(rows)):
            try:exact.simulate(n,list(exact.as_cells(rows[:j]+rows[j+1:])))
            except ValueError as e:need(e.args[0]=='conflicting outputs');out.append([n,j])
            else:raise ValueError('removed necessary bit',n,j)
    return out
def larger():
    return dict(networks=[audit.populations(5,None),audit.populations(5,2),audit.populations(6,2)],
                families=stars.census(6),
                small=tiny_brute())
def tiny_brute():
    out=[]
    for n in range(2,6):
        for lamp in (True,False):
            # Keep the raw labelled solver bounded to avoid repeated
            # coverage enumeration for the full five-way unconstrained case.
            k=n if lamp else n-1
            v=brute.solve(n,n,lamp,k)
            need(v['minimum']==binary.budget(n,n,lamp)[1])
            out.append(v)
    return out
def detailed():
    regions=atlas.census(10,True)
    n=10;m=profiles.catalogue(n)
    return dict(counts=[len(m),sum(x[2]for x in m)],**regions)
def deep():
    out=[]
    for n in (7,8):
        a=profiles.match(n,n,True)
        need(a==(len(profiles.catalogue(n)),sum(z[2]for z in profiles.catalogue(n))))
        out.append(a);print('independent labelled walk',n,a,flush=True)
    b=atlas.python_checks(True)
    c=stars.census(7);need(c['cases']==252711 and c['best']==45)
    a=audit.populations(7,2);need(a['tally']['hit']==1385637)
    print('additional evidence',out,b,c['cases'],a['tally'],flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--quick',action='store_true')
    g.add_argument('--write',action='store_true')
    g.add_argument('--deep',action='store_true')
    a=p.parse_args();need(__debug__)
    want=None if a.write else json.loads(LOCK.read_bytes())
    methods=[('sources',sources),('local',check_cells),('criteria',check_masks),('wire',check_fan),
            ('stars',starsmall),('forms',forms),('small',small),('controls',controls),('witnesses',references),
            ('lean',formal_check),('larger',larger),('cpp',detailed)]
    result={};t=time.monotonic()
    for n,f in methods:
        if a.quick and n in ('lean','larger','cpp'):continue
        r=result[n]=json.loads(encode(f()))
        if want is not None:need(r==want[n],n)
        print('PASS',n,round(time.monotonic()-t,1),'s',flush=True)
    if a.deep:deep()
    need(sources()==result['sources'])
    if a.write:
        E.mkdir(exist_ok=True)
        LOCK.write_bytes(encode(result))
    elif not a.quick:need(result==want)
    print(sha(LOCK))
if __name__=='__main__':main()
