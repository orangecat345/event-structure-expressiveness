"""Direct C++ verifier of exclusion below a given number of states."""
from profiles import *
import shutil,os,subprocess,tempfile,re,time,hashlib
def compile_cut(dir):
    cxx=os.environ.get('CXX')or shutil.which('g++')or shutil.which('clang++')
    path=Path(dir)/('cut.exe'if os.name=='nt'else'cut')
    subprocess.run([cxx,'-std=c++17','-O3','-DNDEBUG',str(ROOT/'cut.cpp'),'-o',str(path)],check=True)
    return path
def test(exe,n,w,lamp,k,budget=0,witness=False,reps=None):
    if reps is None:reps=clean(n,w)
    data=f'{n} {w} {int(lamp)} {k} {budget} {len(reps)}\n'
    for _,a,_ in reps:data+=str(len(a))+' '+' '.join(map(str,a))+'\n'
    a=subprocess.run([str(exe)],input=data,text=True,encoding='ascii',capture_output=True,timeout=18000)
    need(not a.returncode and not a.stderr,a.stderr[-600:])
    tally=[]
    for j,line in enumerate(a.stdout.splitlines()):
        tag,ix,x,*xs=line.split()
        need(int(ix)==j)
        if tag=='S':
            need(not xs)
            tally.append(int(x));continue
        need(tag=='W')
        rows=[('x',v)for v in reps[j][1]]+[('o',int(v))for v in xs]
        proof=simulate(n,list(as_cells(rows)),lamp)
        need(proof['states']==int(x)<k and proof['max_writers']<=w)
        need(budget==0 or proof['bits']<=budget)
        need(witness,'counterexample',n,w,lamp,k,budget,rows,proof)
        return [rows,proof]
    need(not witness and len(reps)==len(tally))
    key=hashlib.sha256(a.stdout.encode()).hexdigest()
    return dict(n=n,w=w,lamp=lamp,price=k,cap=budget,classes=len(tally),
                total=sum(tally),largest=max(tally),digest=key)
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as d:
        g=compile_cut(d)
        t=time.monotonic()
        for n,w,k in ((5,5,13),(7,7,43),(8,8,73),(9,9,125),(10,10,225)):
            print(test(g,n,w,False,k),round(time.monotonic()-t,2),flush=True)
