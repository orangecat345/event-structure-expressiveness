"""One entry for the proof artifacts and upper-bound executions.

    python -B verify.py                 # full, compare with evidence/verified.json
    python -B verify.py --quick         # no compiler/Lean required
    python -B verify.py --write         # create evidence after rechecking
    python -B all_masks.py --jobs 2     # exhaustive optional regeneration
"""
import sys
sys.dont_write_bytecode=True
from reference import HERE,ROOT,demand
from pathlib import Path
from itertools import product
import hashlib,json,argparse,os,random,subprocess,tempfile,time,re
import controller

def freeze(x):
    if isinstance(x,dict):return {str(k):freeze(v)for k,v in x.items()}
    if isinstance(x,(tuple,list)):return list(map(freeze,x))
    if isinstance(x,(set,frozenset)):return sorted(map(freeze,x))
    return x
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def load(name):return json.loads((HERE/'evidence'/name).read_bytes())
def invoke(exe,args=(),rc=0,root=HERE):
    t=subprocess.run([str(exe),*map(str,args)],cwd=root,capture_output=True)
    out=t.stdout.decode('utf8','replace');err=t.stderr.decode('utf8','replace')
    demand(t.returncode==rc,Path(exe).name,t.returncode,out[-800:],err[-800:])
    return out,err
def records(exe,*args):
    out,err=invoke(exe,args)
    demand(not err,'unexpected diagnostic',err)
    return [json.loads(x)for x in out.splitlines()]

def lean_files():
    import catalog
    lean=catalog.c.sat_tool('lean')
    result={}
    for f in sorted(HERE.glob('*.lean')):
        s=f.read_text(encoding='utf8')
        demand(not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s),'unchecked declaration',f.name)
        out,err=invoke(lean,[f.name])
        demand(not err and 'warning:'not in out.lower(),'warning',f.name,out,err)
        ok=[]
        for line in out.splitlines():
            m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
            demand(m,'unexpected Lean output',f.name,line)
            labels=[] if not m.group(2)else m.group(2).split(', ')
            demand(set(labels)<={'propext','Quot.sound','Classical.choice'},'other axioms',line)
            ok.append([m.group(1),labels])
        demand(len(ok)==s.count('#print axioms') and ok,'missing report',f.name)
        result[f.name]=ok
    return result

def small():
    import corner,anchors,packing,grids,observed,rigidity,normal,every
    tables=grids.audit()
    for r in observed.summary()['coordinates']:
        v=r['prices']
        demand(len(v)==8 and v[2]==min(r['third']),'summary')
    return dict(prices=observed.summary(),tables=tables,geometry=anchors.check(),local=corner.audit(),
                separation=packing.check(),fixed_axes=observed.fixed_cuts(),two=observed.two_slots(),
                all_q=every.verify(),normal=[normal.verify(),normal.verify(True)],equality=rigidity.verify())

def robustness(m,seed):
    from corner import step
    rng=random.Random(seed)
    p=[(0,0)]*3
    counts=[0]*36
    c=m.start
    for _ in range(2048):
        controller.compare(m,p,c)
        i=rng.randrange(3)
        moves=[(a,s)for a in range(12)if (s:=step(p[i],a)) is not None]
        a,p[i]=rng.choice(moves)
        counts[12*i+a]+=1
        c=m.step(c,i,a)
    controller.compare(m,p,c)
    demand(min(counts)>0,'port not covered')
    return sum(counts)

def replays(tmp):
    exe=controller.compile_cpp('replay.cpp',tmp)
    results=[]
    # Coverage includes all widths, all three third-width solutions, both
    # nontrivial axis permutations and the tight one- and two-code comparisons.
    cases=[(i,(0,0,0))for i in range(1,9)]+[
        (2,(1,7,2)),(3,(1,1,1)),(3,(1,3,3)),(3,(1,3,7)),(3,(7,7,7))]
    for ix,(w,J)in enumerate(cases):
        p=controller.choose(w,J)
        dst=tmp/'out.bin'
        d=controller.replay(exe,output=dst,named=True,plan=p)
        m=controller.Machine(dst)
        demand(m.masks==J and m.count==p['codes'],'bin header')
        results.append(dict(plan=p,replay=d,export_sha256=digest(dst),steps=robustness(m,17+ix)))
        print('  named',w,J,d['codes'],d['width'],flush=True)
    # Two non-winning tables at the base contract, both replayed using named inputs.
    for kind,count in (('restricted',130925),('standard',131079)):
        p=dict(controller.choose(3),grid='evidence/balanced131079.txt',scheme=kind,codes=count,
               special=0 if kind=='restricted'else None)
        d=controller.replay(exe,named=True,plan=p)
        results.append(dict(plan=p,replay=d))
        print('  alternate',kind,d['codes'],d['width'],flush=True)
    out,err=invoke(exe,['tables/mode.txt','evidence/rejected129618.txt'],2)
    c=json.loads(out)
    demand(c==dict(candidate=129618,empty_targets=567,pairwise_only=0),'negative control')
    lines=err.strip().splitlines()
    demand(lines==['counterexample: code=49231, groups=19,22,31, axis=1, action=3',
        '  (19,22,47) -> 49178 49180','  (19,22,70) -> 49179 49180',
        '  (42,22,70) -> 49179 75667'],'counterexample',lines)
    demand(not set(lines[1].split('->')[1].split())&set(lines[3].split('->')[1].split()),'two-point separation')
    return dict(success=results,rejected=dict(c,lines=lines))

def interleavings(tmp):
    import penultimate,shuffles,fixedwords
    q=penultimate.verify()
    controller_exe=controller.compile_cpp('replay.cpp',tmp)
    m=shuffles.verify(tmp,controller_exe)
    f=fixedwords.check(tmp,controller_exe)
    demand(sum(len(t['hits']) for t in m['trials'])==20,'swap coverage')
    exe=controller.compile_cpp('liftcount.cpp',tmp)
    bounds=[]
    for grid,extra in [*(('tables/w%d.txt'%w,[])for w in range(1,9)),
                       ('evidence/balanced131079.txt',['--thin']),('evidence/balanced131079.txt',[])]:
        v,=records(exe,'tables/mode.txt',grid,*extra)
        demand(sum(int(k)*n for k,n in v['distribution'].items())==v['states'],'bad fibre count')
        bounds.append(v)
    demand([v['limit']for v in bounds]==[1,2,2,4,5,6,3,1,3,3],'shuffle upper bounds')
    return dict(arbitrary_q=q,swap=m,lifts=bounds,fixed=f)

def centres():
    import catalog,five,large,shelter
    c=catalog.test_boundary()
    demand(freeze(c)==load('overlap.json'),'changed triples')
    r=five.check_charts()
    demand(freeze(r)==load('roles.json'),'changed routes')
    return dict(possible=c['possible'],restricted=c['restricted'],routes=len(r),
                expansions=large.extended(),protection=shelter.certify(),geometry=shelter.geometry())

def lower(tmp):
    import prices,crossings,improve,check_surface,observed,branches,last,saturation,double,thin
    p=tmp/'all134.txt'
    q=tmp/'r146.txt'
    exe=controller.compile_cpp('independent.cpp',tmp)
    c=records(exe,p)
    demand(c==records(exe,q,146),'independent mismatch')
    sizes=[len(t.read_bytes().splitlines())for t in (p,q)]
    demand(sizes==[11417,31414],'incomplete census',sizes)
    rows=records(controller.compile_cpp('cube_check.cpp',tmp))
    demand([v['target']for v in rows]==[125096,125418,125692,126196],'middle targets')
    u=prices.audit()
    checks=[crossings.check(w)for w in (6,5)]
    for x,r in zip(checks,rows[1:3]):
        demand(x['lower']==r['target'] and x['examined']==r['leaves'] and
               x['minimum_remaining']==r['minimum_after_neutral'],'middle discrepancy',r,x)
    print('  middle bounds / independent census',sizes,flush=True)
    a,b=improve.standard(),improve.special()
    demand(a['cheapest'][0]==c[1]['full_minimum'] and a['seen']==c[0]['count'] and
           b['minimum']==c[1]['single_fork'],'Python/C++ mismatch')
    print('  two-layer joint fees',flush=True)
    s=check_surface.verify(p)
    v=thin.verify();h=double.verify()
    print('  all marginal families',flush=True)
    m=dict(standard=observed.standard(q),short=observed.short())
    print('  weighted profiles',flush=True)
    k=branches.verify(q)
    print('  separate tariffs',flush=True)
    return dict(independent=c,counts=sizes,charges=[a,b],profiles=s,two_short=h,one_short=v,
                middle=dict(dual=u,cross=checks,other=rows),weighted=m,branches=k,
                older52=saturation.bounds(),last=last.final())

def certificates():
    import catalog
    a=catalog.replay_certificate()
    b=catalog.c.proof(catalog.c.exclude(),'centre')
    demand((a['steps'],b['steps'])==(84155,92045),'LRAT summaries')
    return dict(triple=a,centre=b)
def sources():
    files={}
    inputs=[ROOT/'回程与记忆'/'return43.txt',ROOT/'ChartLRAT.lean',ROOT/'全表与共同归还'/'charts.txt',ROOT/'全表与共同归还'/'centre.lrat.xz']
    for m in list(sys.modules.values()):
        p=getattr(m,'__file__',None)
        if p and Path(p).resolve().is_relative_to(ROOT):inputs.append(Path(p).resolve())
    for p in sorted(set(inputs)):files['reference/'+p.relative_to(ROOT).as_posix()]=digest(p)
    for f in sorted(HERE.iterdir()):
        if f.suffix in ('.py','.lean','.cpp','.xz'):files[f.name]=digest(f)
    for d in ('evidence','tables'):
        for f in sorted((HERE/d).iterdir()):
            if f.is_file() and f.name not in ('verified.json','all_masks.jsonl'):
                files[f.relative_to(HERE).as_posix()]=digest(f)
    return files

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--write',action='store_true')
    a.add_argument('--quick',action='store_true')
    a.add_argument('--part',choices=['lean','replay','centres','lower','lrat','pair','shuffle','brief'])
    ns=a.parse_args()
    if ns.write and (ns.part or ns.quick):a.error('only a full replay may write')
    import corner
    start=time.monotonic()
    with tempfile.TemporaryDirectory()as temp:
        tmp=Path(temp)
        tasks=[('brief',small),('pair',lambda:corner.audit(True)),('centres',centres),('lean',lean_files),
               ('lrat',certificates),('lower',lambda:lower(tmp)),('replay',lambda:replays(tmp)),
               ('shuffle',lambda:interleavings(tmp))]
        data={}
        for label,fn in tasks:
            if ns.part and label!=ns.part:continue
            if ns.quick and label!='brief':continue
            print('Checking',label,flush=True)
            data[label]=freeze(fn())
            print('OK',label,round(time.monotonic()-start,1),'s',flush=True)
        if ns.part or ns.quick:
            print('Selected checks only. No evidence written.')
            return
        data['inputs']=sources()
        out=HERE/'evidence'/'verified.json'
        raw=(json.dumps(data,indent=1,ensure_ascii=False,sort_keys=True)+'\n').encode('utf8')
        if ns.write:out.write_bytes(raw)
        else:
            old=json.loads(out.read_bytes())
            demand(old==data,'evidence changed',[k for k in data if data[k]!=old.get(k)])
        print('Verified',digest(out),flush=True)
        if (out.parent/'all_masks.jsonl').exists():
            import all_masks
            x=all_masks.read()
            print('Ordered masks record',x['configurations'],x['sha256'])
if __name__=='__main__':main()
