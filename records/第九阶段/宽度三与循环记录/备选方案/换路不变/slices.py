"""Rebuild and check S4-invariant five-road libraries."""
from swaps import *
import shutil,os,subprocess,tempfile
def text():
    kinds,price,rows=setup(4)
    lines=[]
    for i,p in enumerate(price):
        m=sum(1<<j for j,q in enumerate(rows)if q>>i&1)
        lines.append(f'{p} {m%(1<<64):x} {m>>64:x}')
    for t in permutations(letters):
        a=[kinds.index(change([x],t)[0])for x in kinds]
        lines.append(' '.join(map(str,a)))
    return '\n'.join(lines)+'\n'
def compile_cpp(d):
    cc=os.environ.get('CXX')or shutil.which('g++')or shutil.which('clang++')
    exe=Path(d)/('layers.exe'if os.name=='nt'else'layers')
    subprocess.run([cc,'-O3','-std=c++17',str(BASE/'layers.cpp'),'-o',str(exe)],check=True)
    return exe
def run(exe,limit,echo=False):
    a=subprocess.run([str(exe),str(limit)],input=text(),capture_output=True,encoding='ascii',timeout=2400)
    need(not a.returncode and not a.stderr,a.returncode,a.stderr[-250:])
    k,p,r=setup(4)
    found=[];table=[]
    for line in a.stdout.splitlines():
        z=line.split()
        if z[0]=='W':
            t=list(map(int,z[1:5]));q=tuple(int(h,16)for h in z[5:])
            need(sum(t)<=limit and len(q)==4 and all(m<(1<<35)for m in q))
            need([sum(p[i]for i in select(m))for m in q]==t)
            need(all((x|y)&j for x,y in combinations(q,2)for j in r))
            if echo and (not found or sum(t)<min(u for u,v in found)):
                print('witness',t,[tuple(k[i]for i in select(m))for m in q],flush=True)
            found.append((sum(t),q))
        elif z[0]=='S':table.append(list(map(int,z[1:])))
        else:need(z[0]=='T' and int(z[1])==sum(b[-1]for b in table)==len(found))
    need(table and a.stdout.splitlines()[-1].startswith('T '))
    return sorted(found),table
def structure(q):
    kinds,_,_=setup(4)
    return [tuple(kinds[i]for i in select(m))for m in q]
def words(q):
    return sorted(x+str(j)for j,row in enumerate(structure(q))for x in expand(row))
if __name__=='__main__':
    import sys,time
    with tempfile.TemporaryDirectory()as tmp:
        g=compile_cpp(tmp)
        for t in map(int,sys.argv[1:]):
            s=time.monotonic()
            result,table=run(g,t,True)
            print(table,len(result),round(time.monotonic()-s,2))
