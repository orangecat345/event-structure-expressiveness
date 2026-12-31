"""Check the 2-writer rendezvous control problem and its source projection.
--quick omits Lean and the seven-way branch search.
--compare additionally requires the original WaitMerge model.
"""
from pathlib import Path
import argparse,os,sys,re,subprocess,hashlib,json
import join,project,classify,enumerate_cells,cover
from join import need
BASE=Path(__file__).resolve().parent
E=BASE/'evidence'
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    return {p.relative_to(BASE).as_posix():sha(p)for p in sorted(BASE.iterdir())+[E/'intent.json']
            if p.suffix in ('.py','.lean','.json')}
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
def negatives():
    rejected=[]
    for name,n,cells,lamp,repeats,reason in [
        ('unstable',2,[((0,1),(0,0,0,1))],False,False,'local update conflict'),
        ('forgotten',3,[join.bank([0,1],'sum')],False,False,'conflicting outputs'),
        ('early',2,join.design(2,'path'),True,False,'lamp'),
        ('repeat',2,join.design(2,'or2'),False,True,'conflicting outputs'),
        ('stale',2,join.design(2,'path'),False,True,'local update conflict')]:
        try:join.simulate(n,cells,lamp,repeats)
        except ValueError as e:
            need(e.args[0]==reason,e.args,name)
            rejected.append([name,reason])
        else:raise ValueError('nonworking network accepted',name)
    return rejected
def extra():
    # Refinement and the bit count need not agree. Check the entire
    # minimum catalogue independently, for all small n.
    lines={}
    for n in range(1,6):
        a=classify.full(n)
        need(sum(row[2]for row in a['fresh']['optimum']if row[0]==join.cost(n)['pairs'])==
             (2 if n==2 else 1))
        need(sum(row[2]for row in a['persistent']['optimum']
                 if row[0]==join.cost(n)['persistent'])==classify.count(n))
        lines[n]=a
    return lines
def underclaim():
    # No partition at a smaller target. A genuine witness would either
    # return or trip the 'better than claimed' assertion.
    a=[]
    for n in range(1,6):
        for lamp,bits in [(True,True),(False,True),(False,False),(True,False)]:
            k=join.cost(n)[('persistent_bits' if lamp else 'cell_bits')if bits else
                            ('persistent'if lamp else'pairs')]
            try:cover.search(n,k-1,lamp,bits)
            except ValueError as e:
                need(e.args==('search exhausted',),e.args)
                a.append([n,lamp,bits,k-1])
            else:raise ValueError('predecessor target feasible',n)
    return a
def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--quick',action='store_true')
    g.add_argument('--write',action='store_true')
    p.add_argument('--compare',action='store_true')
    a=p.parse_args();need(__debug__)
    want=None if a.write else json.loads(LOCK.read_bytes())
    result={}
    for n,f in [('sources',sources),('origin',lambda:project.check_binding(a.compare)),
                ('ports',project.check),('examples',join.check),('reject',negatives),
                ('local',classify.boundary),('all',extra),('below',underclaim),
                ('branch',lambda:[classify.check(n)for n in range(1,7)]),
                ('seven',lambda:classify.check(7)),
                ('cell',lambda:formal('Cell.lean',9)),('prices',lambda:formal('Prices.lean',10))]:
        if a.quick and n in ('seven','cell','prices'):continue
        r=result[n]=json.loads(encode(f()))
        if want is not None:need(r==want[n],n)
        print('PASS',n,flush=True)
    need(sources()==result['sources'])
    if a.write:LOCK.write_bytes(encode(result))
    elif not a.quick:need(result==want)
    print(sha(LOCK))
if __name__=='__main__':main()
