"""One sparse outside region costs 13 codes for two full copies of X.
Both regions cannot simultaneously have size two. In the eight-class
relaxation a sparse region costs 14. Frozen certificate replay uses no solver.
"""
from sources import HERE,demand
import argparse,sys,tempfile,lzma,json,hashlib,subprocess
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
sys.path.insert(0,str(HERE.parent))
from catalog import c as proof
WORDS=('','b','d','c','da','ca','cb','cab','dac')
ORDER=(0,2,3,6,5,4,1,7,8)
RAW_FULL="""0 1 1 1 4 4 3 7 8
9 10 10 10 13 13 12 16 16
9 10 10 10 13 13 12 16 16
9 10 10 10 13 13 12 16 16
8 3 3 3 7 7 28 27 27
8 3 3 3 7 7 28 27 27
27 28 28 28 27 27 13 28 28
16 12 12 12 16 16 7 12 12
16 12 12 12 16 16 7 12 12"""
RAW_SHORT="""0 6 1 1 4 4 3 7
8 14 9 9 12 12 11 15
8 14 9 9 12 12 11 15
12 15 15 15 20 20 14 23
7 23 6 6 20 20 4 23
20 23 23 23 11 11 23 11
12 15 15 15 20 20 14 23
20 23 23 23 11 11 23 11"""

def canonical(word):return 'cab'if word=='cba' else word

def dense(raw):
    names=tuple(dict.fromkeys(map(int,raw.split())))
    return tuple(tuple(names.index(int(x))for x in row.split())for row in raw.splitlines())

def replay(table):
    """Every fresh query is checked on the original words, including cba.
    Even in the relaxation, c is allowed at da, without storing the target."""
    size=len(table)
    demand(size in (8,9)and all(len(x)==size for x in table),'shape')
    words=WORDS[:size]+('cba',)
    def code(x,y):return table[WORDS.index(canonical(x))][WORDS.index(canonical(y))]
    guards={};updates={}
    for h in product(words,repeat=2):
        old=code(*h)
        for i,x in enumerate(h):
            for a,view in zip('abcd',('abcd','abcd','','a')):
                if a in x:continue
                key=(old,i,a,frozenset(view)&frozenset(x))
                can=canonical(x+a)in WORDS
                demand(guards.setdefault(key,can)==can,'guard collision',key)
                if not can or (size==8 and x+a=='dac'):continue
                new=code(*(h[:i]+(x+a,)+h[i+1:]))
                demand(updates.setdefault((old,i,a),new)==new,'update collision',old,i,a)
    all_codes={q for row in table for q in row}
    sets=[]
    for t in (table,list(zip(*table))):
        e=set(t[0]);d=set(t[2]);u=all_codes-e-d
        demand(not e&d,'overlap')
        sets.append(dict(e=sorted(e),d=sorted(d),u=sorted(u)))
    return dict(grid=table,codes=len(all_codes),anchors=sets,keys=[len(guards),len(updates)])

def examples():
    r=replay(dense(RAW_FULL))
    b=replay(dense(RAW_SHORT))
    w=replay(tuple(v[:8] for v in r['grid'][:8]))
    demand([(t['codes'],len(t['anchors'][0]['u']))for t in (r,w,b)]==[(13,2),(13,3),(14,2)],'positive controls')
    demand([len(z['u']) for z in r['anchors']]==[2,3],'other axis')
    return dict(full=r,restricted=w,reduced=b)

# A model with u_x <= 2 and e_x + d_x <= N. Or both u <= 2, no upper cap.
CASES={'short':(8,11),'full':(9,10),'both':(9,None)}

def formula(key):
    n,cap=CASES[key]
    rows=list(product(ORDER[:n],repeat=2))
    ids={};clauses=[]
    def new(k):return ids.setdefault(k,len(ids)+1)
    def add(*a):clauses.append(a)
    def eq(i,j):
        demand(i!=j,'reflexive relation')
        return new((min(i,j),max(i,j)))
    where={r:i for i,r in enumerate(rows)}
    # Direct language definition. Only c and d(a=0) can force a conflict.
    def obligation(i,a):
        x=WORDS[i]
        return None if a in x else canonical(x+a)in WORDS
    for i,j in combinations(range(n*n),2):
        keyvar=eq(i,j)
        for k in range(2):
            x=rows[i][k];y=rows[j][k]
            for a in 'abcd':
                l=obligation(x,a);r=obligation(y,a)
                if l is None or r is None:continue
                if l!=r:
                    if a=='c' or (a=='d'and ('a'in WORDS[x])==('a'in WORDS[y])):add(-keyvar)
                    continue
                if l:
                    u,v=(WORDS.index(canonical(WORDS[z]+a))for z in (x,y))
                    if max(u,v)>=n:continue
                    p=where[rows[i][:k]+(u,)+rows[i][k+1:]]
                    q=where[rows[j][:k]+(v,)+rows[j][k+1:]]
                    if p!=q:add(-keyvar,eq(p,q))
    for i,j,k in combinations(range(n*n),3):
        a,b,h=eq(i,j),eq(i,k),eq(j,k)
        add(-a,-b,h);add(-h,-a,b);add(-b,-h,a)

    def atmost(xs,s,tag):
        def count(i,j):return new(('count',tag,i,j))
        for i,x in enumerate(xs):
            add(-x,count(i,1))
            if i>0:
                for j in range(1,min(s+1,i+1)+1):
                    if j<=i:add(-count(i-1,j),count(i,j))
                    if j>=2:add(-count(i-1,j-1),-x,count(i,j))
        add(-count(len(xs)-1,s+1))

    for k in range(2 if cap is None else 1):
        anchors=[i for i,row in enumerate(rows)if row[k]in (0,2)]
        other=[i for i,row in enumerate(rows)if row[k]not in (0,2)]
        if cap is not None:
            unique=[]
            for j,i in enumerate(anchors):
                u=new(('anchor',i));unique.append(u)
                add(u,*(eq(i,a)for a in anchors[:j]))
            atmost(unique,cap,'anchor')
        fresh=[]
        for j,i in enumerate(other):
            u=new(('outside',k,i));fresh.append(u)
            add(u,*(eq(i,a)for a in anchors+other[:j]))
        atmost(fresh,2,k)
    return len(ids),clauses

def sha(data):return hashlib.sha256(data).hexdigest()
def evidence(key,generate=False):
    nv,cnf=formula(key)
    data=('p cnf %d %d\n'%(nv,len(cnf))+''.join(' '.join(map(str,row))+' 0\n'for row in cnf)).encode('ascii')
    path=HERE/'evidence'/(key+'.lrat.xz')
    with tempfile.TemporaryDirectory()as tmp:
        q=Path(tmp)/key
        f=q.with_suffix('.cnf'); l=q.with_suffix('.lrat')
        f.write_bytes(data)
        if generate:
            demand(not path.exists(),'proof already present')
            cmd=[proof.sat_tool('cadical'),'-q','--seed=1','--lrat','--no-binary',str(f),str(l)]
            r=subprocess.run(cmd,cwd=tmp,capture_output=True,timeout=600)
            demand(r.returncode==20 and b'UNSATISFIABLE'in r.stdout,'not excluded',r.returncode,r.stdout[-250:])
            demand(data==f.read_bytes(),'changed CNF')
            raw=proof.trim(len(cnf),l.read_bytes())
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(lzma.compress(raw,preset=6))
        l.write_bytes(lzma.decompress(path.read_bytes()))
        steps=proof.erase.rup(cnf,l)
        cmd=[proof.sat_tool('lean'),'--run',str(proof.BASE.parent/'ChartLRAT.lean'),str(q)]
        r=subprocess.run(cmd,cwd=tmp,capture_output=True,timeout=600)
        demand(not r.returncode and ('OK %d %d'%(len(cnf),steps)).encode() in r.stdout.splitlines(),
               'Lean failure',r.stdout[-360:],r.stderr[-360:])
        return dict(name=key,variables=nv,clauses=len(cnf),cnf=sha(data),file=sha(path.read_bytes()),steps=steps)

def run(generate=False):
    result=examples()
    for k in CASES:
        v=evidence(k,generate)
        print(v,flush=True)
        result[k+'_proof']=v
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--generate',action='store_true')
    ap.add_argument('--examples',action='store_true')
    z=ap.parse_args()
    print(json.dumps(examples() if z.examples else run(z.generate),indent=1))
