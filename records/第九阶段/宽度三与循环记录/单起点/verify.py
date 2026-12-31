"""Recheck the single-start study.  Use --deep to repeat BOTH quotient searches."""
import sys
sys.dont_write_bytecode=True
import cases,facts,upper,examples,graph
from sources import HERE,REF,demand
import subprocess,tempfile,hashlib,json,argparse,re,os

LOG=HERE/'evidence'/'checked.json'
def evidence_hashes():
    files=[]
    for glob in ['*.py','*.lean','*.cpp','evidence/*.xz','evidence/grids.json','evidence/pairs.json']:
        files.extend(HERE.glob(glob))
    data={f.relative_to(HERE).as_posix():cases.digest(f)for f in sorted(files)}
    for n in ['grids.cpp','witness.py','axes.py','Lift.lean']:
        data['lift/'+n]=cases.digest(REF/'lift'/n)
    return data

def params(C):
    u=facts.singles()
    r=facts.cases_check(C)
    raw=facts.raw(C);L=facts.compress(C)
    demand(len(raw)==1266 and len(L)==185)
    demand(len(facts.TARGET)==len(set(map(facts.canonical,range(64))))==16)
    demand({p for p in facts.PRICES}=={77,78,79,81})
    for q,a in enumerate(facts.PRICES):
        if a==81:demand(all(b==81 for k,b in enumerate(facts.PRICES)if k&q==q))
    lean=(HERE/'GraphCheck.lean').read_text(encoding='utf8')
    price=lean.split('def prices : List Nat := [')[1].split(']')[0]
    demand(tuple(map(int,price.split(',')))==facts.PRICES,'graph lemma differs')
    for k in range(3):
        for p in range(4,13):
            # Weak pair lower bounds and the exact special slice.
            cost=facts.COST[k][min(p-4,6)]
            demand(cost+2*p>=29)
    demand(min(2*w+50+max(4,(29-(w-8)+1)//2)for w in range(8,12))>=81)
    demand(22+9+2*25==81)
    return {'singles':u,'exceptional_pairs':r,'witnesses':examples.check(),
            'rows':[len(raw),len(L)],'price_3':list(facts.PRICES),'products':upper.check(),
            'graphs_4':graph.four_digraphs(),'graphs_5':graph.five_digraphs(),
            'census':{k:{**{a:y[a]for a in 'AB'},'buckets':len(y['rows'])}for k,y in C.items()},
            'source_digests':evidence_hashes()},L

def executable(tmp,name,stdin,status=0):
    exe=cases.compile_cpp(tmp,name)
    r=subprocess.run([exe],input=stdin,cwd=tmp,capture_output=True,timeout=1200)
    demand(r.returncode==status and not r.stderr,name,r.returncode,r.stdout[-200:],r.stderr[-300:])
    return r.stdout.decode('ascii').splitlines(),exe

def products(L,core):
    expected=[]
    for w in range(12,25):
        n=sum(2*r[0]<=w and r[1]+r[0]+2*w+9<=80 for r in L)
        expected.append([w,n,n**3])
    with tempfile.TemporaryDirectory()as tmp:
        for name in ['three','independent']:
            result,p=executable(tmp,name,facts.input_for_triples(L))
            demand([list(map(int,x.split()))for x in result]==expected,name,'wrong triple counts')
            # Negative control. These two arithmetic relaxations need not
            # prove the stronger, graph-independent assertion.
            bad=subprocess.run([p],input=facts.input_for_triples(L,[81]*64),cwd=tmp,capture_output=True)
            demand(bad.returncode==1 and bad.stdout.splitlines()[-1].startswith((b'SURVIVOR',b'COUNTER')),name,'no control')
            print(name,sum(x[-1]for x in expected),'ordered triples, stronger test left candidates',flush=True)
        rows,_=executable(tmp,'last',(' '.join(map(str,facts.PRICES))+'\n').encode())
        demand([list(map(int,q.split()))for q in rows[:-1]]==core['graphs_4'])
        demand(int(rows[-1])==core['graphs_5'])
    return expected

def lean():
    import outside
    exe=outside.proof.sat_tool('lean')
    results={}
    for f in [REF/'lift'/'Lift.lean',HERE/'Five.lean',HERE/'GraphCheck.lean']:
        text=f.read_text(encoding='utf8')
        demand(not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),'unchecked Lean source',f)
        raw=subprocess.run([exe,f.name],cwd=f.parent,timeout=1200,capture_output=True)
        demand(not raw.returncode and not raw.stderr,'Lean',f,raw.stdout[-900:],raw.stderr[-300:])
        lines=raw.stdout.decode('utf8').splitlines()
        demand(lines and len(lines)==text.count('#print axioms'),'unexpected diagnostics',f,lines[:6])
        report={}
        for line in lines:
            m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
            demand(m,'Lean diagnostics',f,line)
            deps=m.group(2).split(', ')if m.group(2)else []
            demand(set(deps)<={'propext','Quot.sound','Classical.choice'},'trust base',deps)
            report[m.group(1)]=deps
        results[f.name]=report
        print('Lean',f.name,len(report),'theorems',flush=True)
    return results

def run(args):
    demand(__debug__ and not(args.write and args.quick),'do not use -O or --quick --write')
    C=cases.read()
    if args.deep:
        demand(not args.quick,'deep and quick are exclusive')
        demand(cases.run_all(args.jobs)==C,'enumeration changed')
    core,L=params(C)
    print('axes, tables, grids, graph check, all 21 products passed',flush=True)
    if args.quick:
        known=json.loads(LOG.read_text(encoding='utf8'))
        demand(all(known[k]==v for k,v in core.items()),'quick check mismatch')
        print('lightweight only, no C++/Lean run; saved histograms used')
        return
    core['ordered']=products(L,core)
    core['lean']=lean()
    import outside
    core['outside']=outside.run()
    as_text=json.dumps(core,ensure_ascii=False,sort_keys=True,indent=1)+'\n'
    if args.write:LOG.write_text(as_text,encoding='utf8',newline='\n')
    demand(as_text==LOG.read_text(encoding='utf8'),'verification differs from log')
    print('PASS',('fresh censuses' if args.deep else 'saved censuses'),cases.digest(LOG))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--deep',action='store_true')
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--write',action='store_true',help='explicitly replace checked.json')
    run(ap.parse_args())
