"""Audit the 1 ps results. Python 3.11+, standard library. Default also
runs the independent checkers, re-optimizes and calls Lean 4.34.1. No network.
--archive additionally reparses the private raw logs on the owning machine.
"""
import argparse,hashlib,json,lzma,os,re,shutil,subprocess,sys,tempfile,time
from pathlib import Path
import readout as A
from readout import need,E,R
ROOT=E.parent
LOCK=E/'checks.json'
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def sources():
    p=ROOT.parent
    upstream=p/'evidence'/'checks.json'
    raw=json.loads(upstream.read_bytes())
    for name,h in raw['sources'].items():need(sha(p/name)==h,name)
    src=[f for f in ROOT.iterdir() if f.suffix in ('.sh','.sv','.py','.lean')]
    src.extend(f for f in E.iterdir() if f!=LOCK and f.is_file())
    return {'../evidence/checks.json':sha(upstream),**{f.relative_to(ROOT).as_posix():sha(f)for f in sorted(src)}}
def stimulus():
    import matchbuild as J,matrixbuild as G,window
    need(J.make()==J.DST.read_bytes())
    need(G.make()==G.DST.read_bytes()and G.document()==G.LOCK.read_bytes())
    return dict(grid=len(list(G.rows())),wave=len(list(G.rows(True))),
             outer_and_inner={k:[[window.sample(p,e,w)for e in (0,1)]for p,w in zip(v,(292,233,122,121))] for k,v in window.load().items()})
def readings():
    import audit
    out={}
    for kind in ('pin','fifo'):
        m,z=A.stored(kind)
        size=sum(map(len,z.values()))
        need(size==m['observations'])
        out[kind]=size
    a=audit.test()
    out.update(raw_fifo=a['fifo']['skew1'],transfer=a['transfer'])
    return out
def interface():
    # Future-facing tool, independent from the sealed R08 kernel and R11 definition.
    from collections import Counter
    import play,fitcheck,compare,joint,window
    z=ROOT/'准入'/'evidence'
    paths=[E/'newtests.jsonl.xz',z/'captured.jsonl.xz',z/'tilt'/'captured.jsonl.xz',z/'entry'/'captured.jsonl.xz']
    stages=window.load()['front']
    data={}
    for rnd,p in enumerate(paths,8):
        labels=Counter()
        lines=lzma.decompress(p.read_bytes()).splitlines()
        need(len(lines)==49152)
        for i,line in enumerate(lines):
            c,v=json.loads(line)
            item=joint.Read(*v)
            need((item.id,c,item.row)==(0,i//12288,1+i%12288))
            a=play.model(stages[c],'front',c,item.s,item.w0,item.w1,item.x,item.changed)
            r=a['decision']
            need(r['wave']==fitcheck.intervals(item.lag,item.high,item.lag2,item.high2))
            need(len(r['wave'])==item.rises==item.falls and r['label']==compare.outcome(item))
            labels[r['label']]+=1
        data[str(rnd)]=dict(labels)
    return data
def score():
    import blind,future
    x,y,t=blind.run()
    need(x=='7c45f0190ce0410d7d3d33c2e1ad33f9024edd7330ca4b70e40bce1fd244b60f')
    need(y=='b818aee8bb0e03831e3ce442addd2040cfa8ad89d2b0606ad84b56b4711b8b18')
    r=future.evaluate()
    need(not r['errors']and r['scores']['all']['both']==49152)
    return dict(sealed=x,forecast=y,counts=t,scores=r['scores'],histogram=r['answers'])
def lesson():
    import lesson as L
    b=L.make()
    if L.BOOK.exists():need(L.BOOK.read_bytes()==b)
    return dict(sha256=R.digest(b),bytes=len(b))
def analytic():
    import fitcheck
    d=fitcheck.run()
    n=sum(v.get('exact',0)for v in d['pulses'].values())
    m=sum(d['analytic']['exact'].values())
    need(not d['counterexample']and n==349304 and m==143324)
    return dict(match=n,wide=m,byjob=d['pulses'])
def gates():
    import scopecheck
    d=scopecheck.run()
    return dict(zeros=d['zero_data'],example=d['case157'])
def banks():
    import bankcheck as B,splitbank as L
    a=B.check();b=L.verify();z=L.contrast()
    need(R.pack(z)==(E/'contrast.json').read_bytes())
    return dict(untagged=a,tagged=b,distinguish={k:[t['price'],t['depth_first'],t['depth_second']]for k,t in z.items()})
def context():
    import context as X
    a=X.run()
    need(a['observations']==169256)
    return dict(removed=a['blocked'],tariffs=a['checks'])
def optimize():
    import cover as H,splitbank as L,tariffs,compare,envelope
    def compact(d):
        return {task:{kind:len(t)for kind,t in rec['curves'].items()}for task,rec in d.items()}
    a=compact(H.run());b=compact(L.run())
    c=tariffs.run()
    j=compare.run()
    q=envelope.run()
    return dict(regions=a,labeled=b,joint=len(j),uniform=c['uniform'],menus=len(q['prices']))
def formal():
    bin='lean.exe'if os.name=='nt'else'lean'
    default=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/bin
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(default) if default.exists() else 'lean'))
    out={}
    with tempfile.TemporaryDirectory()as temp:
        for name in ('Context.lean','Windows.lean'):
            f=ROOT/name;src=f.read_text('utf8')
            need(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b',src))
            shutil.copyfile(f,Path(temp)/name)
            r=subprocess.run([cmd,name,'-o',f.stem+'.olean'],cwd=temp,
                env=dict(os.environ,LEAN_PATH=temp),capture_output=True,encoding='utf8')
            need(not r.returncode and not r.stderr,r.stdout,r.stderr)
            checked=[]
            for line in r.stdout.splitlines():
                g=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
                need(g,line)
                ys=[]if not g[2]else g[2].split(', ')
                need(set(ys)<={'propext','Quot.sound','Classical.choice'})
                checked.append([g[1],ys])
            need(len(checked)==src.count('#print axioms')==9)
            out[name]=checked
    return out
def run(quick=False,write=False,archive=False):
    start=time.perf_counter()
    if archive:
        import archivecheck
        archivecheck.run()
    import checkgrid,checktime,play
    todo=[('sources',sources),('inputs',stimulus),('records',readings),('probe',gates),
         ('grid',checkgrid.verify),('held_out',score),('book',lesson),('interface',interface)]
    if not quick:
        todo.extend([('arcs',analytic),('timing',checktime.audit),('sender',context),
               ('thresholds',banks),('recompute',optimize),('play',play.selftest),('formal',formal)])
    expected={}if write else json.loads(LOCK.read_bytes())
    log={}
    for k,fn in todo:
        print('start',k,flush=True)
        v=log[k]=json.loads(json.dumps(fn()))
        if not write:need(v==expected[k],k)
        print('PASS',k,round(time.perf_counter()-start,1),'s elapsed',flush=True)
    if write:
        need(not quick and sources()==log['sources'])
        LOCK.write_bytes(R.pack(log))
    elif not quick:need(set(expected)==set(log))
    print(LOCK.name,sha(LOCK),flush=True)
if __name__=='__main__':
    if not __debug__:raise ValueError('do not disable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--quick',action='store_true')
    g.add_argument('--write',action='store_true',help='regenerate comparison baseline only after reviewing all changes')
    p.add_argument('--archive',action='store_true')
    run(**vars(p.parse_args()))
