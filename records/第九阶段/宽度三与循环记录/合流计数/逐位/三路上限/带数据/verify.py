"""Replay of the selected-data theorem and CHP-derived step relations.
Default includes Lean and the local Icarus test. --deep adds larger
independent labelled-space and topology checks. --compare uses Guard v3.
"""
from pathlib import Path
import os,sys,json,re,subprocess,hashlib,argparse,time
from source import HERE as BASE,E,TWO,walk,read,need
import payload,bridge,bounds,touch,smallor,steps
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    files=[p for p in sorted(BASE.iterdir())if p.suffix in ('.sv','.py','.lean')]
    files+=sorted(E.glob('input*.json'))
    files+=[TWO,BASE.parent/'evidence'/'checks.json',BASE.parents[1]/'evidence'/'checks.json']
    files+=[BASE.parent/(x+'.py')for x in ('tiers','gap')]
    files+=[BASE.parents[1]/(x+'.py')for x in ('binary','stars','exact','profiles','loss')]
    files+=[BASE.parents[2]/'join.py']
    return {Path(os.path.relpath(f,BASE)).as_posix():sha(f)for f in files}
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


def fixtures(compare):
    table=[]
    for n in range(2,12):
        for w in (1,2,8):
            g=read(n,compare,w)
            z=walk(g)
            need(z['roles']['selected']==0 and z['roles']['bits']==w)
            for clear in (True,False):
                q=1<<w
                row=bridge.design(g,q,clear)
                need(row['full_word_alphabet'] and row['optimum']==payload.value(n,q)+(1 if clear else q))
            table.append(z)
    need(steps.RTL.read_bytes()==steps.models())
    return dict(inputs=table,controls=bridge.controls(),cases=bridge.cases())
def tests():
    a=steps.run()
    z=sum(row[-1]for row in a)
    need(len(a)==48 and z==262*(6*(259+2819)+4*11),z)
    return dict(runs=a,total=z,mutations=steps.fault())
def frontier(lo,hi,wide=False):
    out=[]
    for n in range(lo,hi+1):
        z=payload.enumeration(n,wide)
        need(z['frontier']==payload.estimates(n))
        out.append(z)
        print('independent space search',n,z['stats']['nodes'],z['frontier'],flush=True)
    return out
def main():
    p=argparse.ArgumentParser(description=__doc__)
    m=p.add_mutually_exclusive_group()
    for x in ('deep','quick','write'):m.add_argument('--'+x,action='store_true')
    p.add_argument('--compare',action='store_true')
    a=p.parse_args()
    need(__debug__)
    want=None if a.write else json.loads(LOCK.read_bytes())
    path=[('sources',sources),('binding',lambda:fixtures(a.compare)),
       ('numbers',bounds.audit),('links',touch.cases),('special',touch.gadget),
       ('small',lambda:frontier(1,9)),('wide',lambda:frontier(4,9,True)),('price',lambda:formal('Price.lean',9)),
       ('slices',lambda:formal('Slices.lean',7)),('sparse',smallor.census),
       ('sv',tests),('more',lambda:frontier(10,11))]
    result={};t=time.monotonic()
    for key,f in path:
        if a.quick and key in ('price','slices','sparse','sv','more','wide'):continue
        if key=='more'and not(a.deep or a.write):continue
        v=result[key]=json.loads(encode(f()))
        if want is not None:need(want[key]==v,key)
        print('PASS',key,round(time.monotonic()-t,1),flush=True)
    need(result['sources']==sources())
    if a.write:LOCK.write_bytes(encode(result))
    elif a.deep:need(encode(result)==LOCK.read_bytes())
    print(sha(LOCK))
if __name__=='__main__':main()
