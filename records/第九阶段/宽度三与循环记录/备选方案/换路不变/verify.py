"""Replay the table, price checks, encoder, exchange thresholds and exact
search. --quick skips Lean, the C++ slice enumeration and n=5 searches.
"""
from pathlib import Path
import argparse,os,sys,re,subprocess,hashlib,json,time
import swaps,menus,spectrum,wreath,check40,code40
from swaps import BASE,E,need,pairs,letters
from menus import put
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    t=sorted(p for p in BASE.iterdir()if p.suffix in ('.py','.cpp','.lean'))
    return {p.name:sha(p)for p in t+[E/'short40.txt',BASE.parent/'library.py',menus.L.UP/'quotes.json']}
def formal(name,expected):
    default=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/'lean.exe'
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(default)if default.exists()else'lean'))
    f=BASE/name
    raw=f.read_text('utf8')
    need(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b',raw))
    a=subprocess.run([cmd,f.name],cwd=BASE,capture_output=True,encoding='utf8',timeout=300)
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
def theory():
    return dict(blocks=spectrum.exact_uniform(),flips=spectrum.pairswap(),layers=wreath.verify(),
                adversaries=spectrum.try_all(100),grid=[spectrum.simple(n)for n in range(1,51)])
def negatives():
    for f,n,why in [(('000','011','023','112','222','333'),'equivariant','tie'),
                    (swaps.seed,'equivariant','tie5')]:
        need(menus.passes(f,n)and not menus.passes(f,'whole'),why)
    z=check40.data()
    try:check40.upper(z[1:])
    except ValueError as x:need(x.args[0]=='missed');counter=x.args[1]
    else:raise ValueError('accepted a damaged catalogue')
    for n in range(1,6):
        a,b,c=(swaps.setup(n,h)[-1]for h in (False,True,'priority'))
        need(all((x&y)==y and (y&z)==z for x,y,z in zip(a,b,c)))
    return dict(bad=counter,rejected=3)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--write',action='store_true')
    g.add_argument('--quick',action='store_true')
    a=p.parse_args()
    need(__debug__)
    want=None if a.write else json.loads(LOCK.read_bytes())
    result={}
    def full():
        z=menus.bank(result['all'],result['layers'])
        if a.write:menus.F.write_bytes(put(z))
        need(menus.F.read_bytes()==put(z))
        return menus.audit_catalogue()
    checks=[('sources',sources),('theory',theory),('forty',check40.test),
        ('address',code40.test),('controls',negatives),('small',lambda:menus.check_all(True)),
        ('arithmetic',lambda:formal('Order.lean',10)),('proof',lambda:formal('Three.lean',6)),
        ('layers',menus.layer_test),('all',menus.check_all),('catalogue',full),('areas',menus.audit_catalogue)]
    t=time.monotonic()
    for key,f in checks:
        if a.quick and key in ('arithmetic','proof','layers','all','catalogue'):continue
        out=f()
        result[key]=out
        if want is not None:need(put(out)==put(want[key]),key)
        print('PASS',key,round(time.monotonic()-t,1),flush=True)
    need(result['sources']==sources())
    if a.write:LOCK.write_bytes(put(result))
    elif not a.quick:need(put(result)==LOCK.read_bytes())
    print(sha(LOCK))
if __name__=='__main__':main()
