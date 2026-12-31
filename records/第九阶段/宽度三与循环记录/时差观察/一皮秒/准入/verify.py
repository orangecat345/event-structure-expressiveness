"""Check the threshold theorems, generated profiles and held-out results.
Python >=3.11. --quick skips only Lean. --archive re-extracts from the
owner's local logs and prior annotated inputs, never connects to the VM.
"""
from pathlib import Path
import argparse,sys,hashlib,json,re,os,tempfile,subprocess,shutil,time
import profiles
from profiles import BASE,need
import frontier,tilt,entry,admit,checksweep,checktilt,checkentry
import trial9,trial10,trial11
from frontier import E,R
LOCK=E/'checks.json'
MODULES={'Contracts':16,'Profiles':21,'Widths':8,'Directed':12,'Entry':14,'Design':5}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    upstream=BASE.parent/'evidence'/'checks.json'
    need(sha(upstream)=='7cd0c9b353debe22669669887c877f47da5b56c8d986168aa68bc4ce90775d4c')
    for n,h in json.loads(upstream.read_bytes())['sources'].items():need(sha(BASE.parent/n)==h,n)
    sources=[p for p in BASE.iterdir() if p.suffix in {'.py','.lean'}]
    sources.extend(p for p in E.rglob('*')if p.is_file()and p!=LOCK)
    return {'../evidence/checks.json':sha(upstream),**{p.relative_to(BASE).as_posix():sha(p)for p in sorted(sources)}}
def constants():
    profile=profiles.run()
    m=(BASE/'Entry.lean').read_text('utf8')
    d=(BASE/'Directed.lean').read_text('utf8')
    w=(BASE/'Widths.lean').read_text('utf8')
    p=profiles.stages()
    g=entry.gates()
    for side,pfx,letter in [('front','f','F'),('back','b','B')]:
        for c,t in enumerate(p[side]):
            u=g[side][c]
            clock=f'{letter}{c}'
            val=', '.join(str(u[h])for h in ['up','down','high'])
            # Spaces are free in records, numbers and order are not.
            need((f'def {clock} : Clock := ⟨{val}⟩').replace(' ','')in m.replace(' ',''))
            for x in 'IJ':
                name=pfx+str(c)+x
                arg='X Y U'if x=='I'else'Y X V'
                if side=='back':
                    need(f'stableGate {clock} {name} {arg}'in m)
                    need(f'band {name} {admit.NOM[c]} e J'in w)
                else:
                    for y in t['capture']:
                        su,ho=y['setup'],y['hold']
                        need(f'dataGate {clock} {name} {arg} D {su} ({ho})'in m)
                        need(f'accept {name} {arg} D {su} ({ho})'in d)
                        need(f'dataBand {name} {admit.NOM[c]} e J D ({su}) ({ho})'in w)
    return dict(profiles=profile,gates=g)
def observed():
    d={}
    for x,f,t in [(9,frontier,trial9),(10,tilt,trial10),(11,entry,trial11)]:
        h=f.run()
        m=json.loads(t.META.read_bytes())
        need(h['sealed']==m['commit']==m['changed']['sealed.json'])
        need(m['observations']==49152 and len(m['outputs'])==52 and len(m['inputs'])==15)
        for k,v in m['logs'].items():
            need(not v['compile_warnings']and v['exits']==['nominal exit 0','new1 exit 0','focus1 exit 0'])
            bad=[j for j,p in enumerate(v['nominal']['totals'])if p[1]]
            need(bad==([]if k=='rtl'else[11,29]))
            if k!='rtl':
                a=v['annotation']
                need([a[y]for y in ['Annotated instances','IOPATH','INTERCONNECT','TIMINGCHECK(ALL)']]==[663,1477,726,1088])
        d[str(x)]=dict(h,captured=m['decoded_sha256'],focus=sum(v.get('vcd',{}).get('known',0)for v in m['logs'].values()))
    return d
def scans():
    z=checksweep.loop()
    w=checksweep.check()
    y=checktilt.check()
    x=checkentry.check()
    need(not any([w['errors'],y['errors'],y['violations'],x['errors'],x['probes']['errors']]))
    need(w['scores']['all']['both']==y['score']['all']['match']==x['scores']['all']['hit']==49152)
    need([a['pass']for a in [w['scores']['inside_rect'],y['score']['admitted'],x['scores']['admitted']]]==[16684,23232,9504])
    need(z['asymmetric_ok']==4992 and z['all']==24016)
    early=checksweep.prior()|set(frontier.vectors())|set(tilt.plans())
    need(len(early)==187097 and min(min(r[:2])for r in early)==50)
    old={}
    for c,p in enumerate(profiles.stages()['front']):
        h=entry.gates()['front'][c]['up']
        hist={}
        for a,b,s,t,_,f in entry.plans():
            if min(a,b)>=h:continue
            r=entry.D.evaluate(p,s,a,b,t,f)
            hist[r.label]=hist.get(r.label,0)+1
        old[str(c)]=hist
    need(sum(h.get('1',0)for h in old.values())==12032 and x['scores']['blank']['rows']==13568)
    return dict(closed=z['status'],classified=[w['counts'],y['classes'],x['classes']],traces=x['probes']['totals'],
           overlap=[sum(w['overlap']['in_previous'].values()),y['overlap']['overlap'],x['repeat']],
           original_extrapolated=old)
def formal():
    default=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/'lean.exe'
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(default) if default.exists()else'lean'))
    out={}
    with tempfile.TemporaryDirectory()as temp:
        for name,n in MODULES.items():
            f=BASE/(name+'.lean')
            source=f.read_text('utf8')
            need(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b',source),f)
            shutil.copyfile(f,Path(temp)/f.name)
            r=subprocess.run([cmd,f.name,'-o',name+'.olean'],env=dict(os.environ,LEAN_PATH=temp),
                cwd=temp,capture_output=True,encoding='utf8',timeout=600)
            need(r.returncode==0 and not r.stderr,f,r.stdout[-500:],r.stderr[-500:])
            lines=out[name]=[]
            for t in r.stdout.splitlines():
                a=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",t)
                need(a,t)
                deps=a[2].split(', ') if a[2]else[]
                need(set(deps)<={'propext','Quot.sound','Classical.choice'})
                lines.append([a[1],deps])
            need(len(lines)==source.count('#print axioms')==n)
            print('Lean',name,n,flush=True)
    return out
def archive():
    entry.extract()
    for i in (trial9,trial10,trial11):
        print('private local reparse',i.__name__,i.source()['decoded_sha256'],flush=True)
    print('private probe projection',checkentry.probes(),flush=True)
def run(args):
    need(__debug__ and not (args.quick and args.write))
    start=time.perf_counter()
    if args.archive:archive()
    expected=None if args.write else json.loads(LOCK.read_bytes())
    got={}
    for k,fn in [('sources',sources),('constants',constants),('sealed',observed),('scores',scans),('menu',admit.selftest),('formal',formal)]:
        if args.quick and k=='formal':continue
        result=got[k]=json.loads(json.dumps(fn()))
        if expected is not None:need(result==expected[k],k)
        print('PASS',k,round(time.perf_counter()-start,1),'seconds elapsed',flush=True)
    if args.write:
        need(got['sources']==sources())
        LOCK.write_bytes(R.pack(got))
    elif not args.quick:need(got==expected)
    print('checks.json',sha(LOCK))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--quick',action='store_true')
    g.add_argument('--write',action='store_true',help='generate a new lock after deliberate review')
    p.add_argument('--archive',action='store_true')
    run(p.parse_args())
