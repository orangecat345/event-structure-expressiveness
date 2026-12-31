"""Lifts of a centre with 51 maximal faces. Discovery code relies on the
previous classified cover directory. New output stays local to this study."""
from reference import ROOT, HERE, demand
import sys,subprocess,os
from pathlib import Path
from collections import Counter
from itertools import combinations
sys.path.insert(1,str(ROOT/'全表与共同归还'))
import centre as c
import labelled as lab
sys.path.insert(0, str(HERE))
def centre_formula(m=44,slots=3,triplicate=False):
    s=c.Exact()
    cell={h:s.var(h)for h in c.C}
    triple=[]
    for x in c.V:
        L=[cell[h] for h in c.row[x]]
        s.add(*L)
        aux=s.count(L,slots)
        if len(aux)>2:triple.append(aux[2])
    if triplicate:s.add(*triple)
    for h in c.C:
        for t in c.HIT[h]:
            if h!=t:s.add(-cell[h],-cell[t])
        for z in c.targets(c.OCC[h]):
            s.add(-cell[h],*(cell[t]for t in sorted(c.options(z))))
    for end in (0,-1):
        fixed=0
        extra=[]
        for x in c.V:
            L=[cell[h]for h in c.row[x]if h[end]==x]
            if not L:continue
            v=s.count(L,slots)
            if len(L)==len(c.row[x]):fixed+=1;v=v[1:]
            extra+=v
        demand(fixed==41,'fixed')
        s.atmost(extra,m-fixed)
    for x in sorted(c.Z-c.W):s.add(*(cell[h]for h in sorted(c.STORE[x])))
    return s,cell
def solve(s,key='test',cert=False):
    root=HERE/'scratch'
    root.mkdir(exist_ok=True)
    q=root/(key+'.cnf')
    q.write_bytes(s.byte())
    cmd=[c.sat_tool('cadical'),'-q','--seed=1']
    if cert:cmd+=['--lrat','--no-binary',str(q),str(q.with_suffix('.lrat'))]
    else:cmd.append(str(q))
    p=subprocess.run(cmd,capture_output=True,timeout=600)
    demand(p.returncode in (10,20),'failed',p.stderr[-500:])
    if p.returncode==20:return None
    return {int(a)for line in p.stdout.splitlines() if line[:2]==b'v ' for a in line[1:].split() if int(a)>0}

def propagate(H,cap=3,fixed=()):
    must=[set(c.OCC[b]) for b in H]
    may=[set(c.EXT[b]) for b in H]
    for j,v in fixed:must[j].add(v)
    while True:
        old=(sum(map(len,must)),sum(map(len,may)))
        for i in range(len(H)):
            may[i]={x for x in may[i] if all(c.agrees(x,u)for u in must[i])}
            if not must[i]<=may[i]:return 'incompatible'
        poss=[set()for _ in range(256)]
        req=[set()for _ in range(256)]
        for i,L in enumerate(must):
            for x in L:req[x].add(i)
            for x in may[i]:poss[x].add(i)
        for x,T in enumerate(poss):
            if not T or len(req[x])>cap:return 'coverage'
            if len(T)==1:must[next(iter(T))].add(x)
            if len(req[x])==cap:
                for i in T-req[x]:may[i].discard(x)
        for i,H0 in enumerate(must):
            for a in [1<<b for b in range(8)]:
                image={x^a for x in H0 if x&a}
                if not image:continue
                S=set.intersection(*(poss[u]for u in image))
                if not S:return 'action'
                if len(S)==1:must[next(iter(S))].update(image)
                may[i]-={x for x in may[i] if x&a and not (S&poss[x^a])}
        if old==(sum(map(len,must)),sum(map(len,may))):return must,may

def lift_test(F,cap=3):
    if any(not 1<=sum(x in h for h in F)<=cap for x in range(256)):return False
    for h in F:
        if any(not c.agrees(x,y)for x,y in combinations(h,2)):return False
        for a in [1<<i for i in range(8)]:
            I={x^a for x in h if x&a}
            if not any(I<=g for g in F):return False
    return True

def survivors(cap=3):
    for i,h in enumerate(c.records()):
        if len(h)!=44:continue
        t=propagate(h,cap)
        if type(t)==str:continue
        A,B=t
        yield i,A,B

def replay_certificate(generate=False):
    import lzma,hashlib,shutil,tempfile
    s,_=centre_formula(triplicate=True)
    cnf=s.byte()
    art=HERE/'nothree.lrat.xz'
    if generate:
        demand(solve(s,'nothree',True) is None,'SAT found')
        a=HERE/'scratch'/'nothree.lrat'
        b=c.trim(len(s.F),a.read_bytes())
        art.write_bytes(lzma.compress(b,preset=5))
    with tempfile.TemporaryDirectory()as folder:
        root=Path(folder)/'centre3'
        q=root.with_suffix('.cnf');q.write_bytes(cnf)
        l=root.with_suffix('.lrat')
        with lzma.open(art,'rb')as src,l.open('wb')as dest:shutil.copyfileobj(src,dest)
        t=c.erase.rup(s.F,l)
        print('RUP OK',len(s.F),t,flush=True,file=sys.stderr)
        p=subprocess.run([c.sat_tool('lean'),'--run',str(ROOT/'ChartLRAT.lean'),str(root)],
                         capture_output=True,cwd=folder,timeout=1500)
        demand(p.returncode==0 and f'OK {len(s.F)} {t}' in p.stdout.decode('utf8'),
               'LRAT failed',p.returncode,p.stdout[-300:],p.stderr[-300:])
        return dict(variables=len(s.ids),clauses=len(s.F),steps=t,
                cnf_sha256=hashlib.sha256(cnf).hexdigest(),checked=['Python RUP','Lean LRAT'])

def test_boundary():
    from collections import defaultdict
    details=[]
    history=Counter()
    restricted=[]
    for i,A,B in survivors(3):
        hist=Counter(x for g in B for x in g)
        history[max(hist.values())]+=1
        lo,hi=lab.has(A),lab.has(B)
        demand(lo==hi,'containment disagreement',i)
        if not lo:
            good=0
            for F in lab.genall(A,B):
                if lift_test(F):good+=1
            restricted.append((i,good))
        if max(hist.values())<=2:continue
        H=c.records()[i]
        for x,n in sorted(hist.items()):
            if n<3:continue
            slot=[j for j,g in enumerate(B)if x in g]
            t=propagate(H,3,[(j,x) for j in slot])
            demand(not isinstance(t,str),'no triple',i)
            a,b=t
            demand(lift_test(a),'not closed',i,x)
            post=defaultdict(set)
            for j,h in enumerate(a):
                for d in range(8):
                    m=1<<d
                    I={u^m for u in h if u&m}
                    if not I:continue
                    target=[k for k,v in enumerate(a)if I<=v]
                    demand(len(target)==1,'tie',i,j,d)
                    for u in I:post[target[0],u].add((j,m))
            start=next(j for j,h in enumerate(a)if 255 in h)
            reachable={(start,255)}
            for v in range(7,-1,-1):
                for (j,y),arrows in post.items():
                    if y.bit_count()==v and any((k,y|m) in reachable for k,m in arrows):
                        reachable.add((j,y))
            actual=Counter(y for j,y in reachable)
            demand(len(actual)==256 and max(actual.values())<=2,'unanticipated reach',i)
            chart=Counter()
            for k in range(16):
                W={c.named(u,k) for u in c.V}
                T={frozenset(h&W) for h in a}
                chart[7+len([u for u in T if not any(u<v for v in T)])]+=1
            details.append(dict(index=i,x=x,three=slot,chart=chart,without_input=[j for j in slot if not post[j,x]],
                    reachable_width=max(actual.values()),reachable_codes=len(set(j for j,y in reachable))+7,
                    no_reg_faces=[sorted(u)for u in a]))
    demand(history=={2:53,3:3} and restricted==[(439,4),(481,1),(541,39),(544,28),(556,13)],'unexpected',history,restricted)
    return dict(possible=history,restricted=restricted,details=details)

if __name__=="__main__":
    r=test_boundary(); print(r["possible"], r["restricted"])
