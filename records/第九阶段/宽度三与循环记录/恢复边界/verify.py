"""Verify both barriers. --quick uses integer arithmetic and the saved table.
Ordinary replay also runs Lean and a diagnostic Decimal calculation.
"""
from pathlib import Path
import argparse,os,sys,re,subprocess,hashlib,lzma,json
from itertools import product
import bounds as B
from bounds import need,E
BASE=E.parent
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    return {p.relative_to(BASE).as_posix():sha(p)for p in sorted(BASE.iterdir())+[E/'slopes.txt.xz']
            if p.suffix in ('.py','.lean','.xz')}
def encode(d):return json.dumps(d,sort_keys=True,ensure_ascii=False,indent=1).encode()+b'\n'
def bits(p,q,n):
    a,b=p**n,q**n
    k=(a//b).bit_length()
    if a==b<<(k-1):k-=1
    need((b<<(k-1))<a<=b<<k)
    return k
def integer():
    need([bits(a,b,40)for a,b in [(5,2),(256309246,10**8),(3,1)]]==[53,55,64])
    a=[bits(25627,10**4,n)for n in range(1,110)]
    b=[bits(256309246,10**8,n)for n in range(1,110)]
    need(a[:-1]==b[:-1]and (a[-1],b[-1])==(148,149))
    need(25627**109<2**148*10000**109 and 256309246**109>2**148*(10**8)**109)
    need(2*B.S*9<53*3**53*8 and 26*5+1<132)
    # The two-column local implication, ignoring finer data that can
    # only remove cases. x,z,y,f are assigned E,D or U.
    cases=[]
    for x,z,y,f in product('EDU',repeat=4):
        if x=='E'or z=='E'or x=='D'and y=='D':continue
        if z=='D'and (f=='D'or y=='E'):continue
        if z=='U':need(z=='U');port='P(z)'
        elif y=='D':need(x=='U'and z=='D');port='Q(x)'
        else:need(y=='U'and f!='D');port='Q(y)'
        cases.append(x+z+y+f+':'+port)
    return dict(first_change=[109,a[-1],b[-1]],bits40=[53,55,64],calls=cases)
def negatives():
    out=[]
    for op in ('upper endpoint','lower endpoint','slope order','system lower','method ceiling'):
        b=B.data();l=b[-1];limits=B.LIMITS;targets=B.TARGETS
        if op=='upper endpoint':l[0][0]*=2
        elif op=='lower endpoint':l[0][1]//=2
        elif op=='slope order':l[1][0]=1
        elif op=='system lower':targets={16:{2:256309247}}
        else:limits={2:240000000}
        try:B.check(b,limits,targets)
        except ValueError as e:
            need(e.args[0]==op,e.args)
            out.append(op)
        else:raise ValueError('admitted broken check',op)
    return out
def formal():
    default=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/'lean.exe'
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(default)if default.exists()else'lean'))
    f=BASE/'Recover.lean'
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
    need(len(v)==raw.count('#print axioms')==7)
    return v
def trial():
    from decimal_check import sweep
    return sweep(E/'slopes.txt.xz')
def run():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--quick',action='store_true')
    g.add_argument('--write',action='store_true')
    a=p.parse_args();need(__debug__)
    want=None if a.write else json.loads(LOCK.read_bytes())
    result={}
    for n,f in [('sources',sources),('integer',integer),('barriers',lambda:B.check(B.data())),
                ('reject',negatives),('formal',formal),('decimal',trial)]:
        if a.quick and n in ('formal','decimal'):continue
        r=result[n]=json.loads(encode(f()))
        if want is not None:need(r==want[n],n)
        print('PASS',n,flush=True)
    need(sources()==result['sources'])
    if a.write:LOCK.write_bytes(encode(result))
    elif not a.quick:need(result==want)
    print(sha(LOCK))
if __name__=='__main__':run()
