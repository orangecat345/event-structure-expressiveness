"""Input to pairgrid.cpp.  Weak means that no three local classes are
persistently separated. A line is active if its full local quotient is strong.
"""
from sources import *
from axes import tables,survivors,mask,data,incompatible
from itertools import combinations,product
from functools import lru_cache
import subprocess,tempfile
@lru_cache(None)
def restrictions():
    pairs=tuple(combinations(range(8),2))
    def blocks(t):return frozenset((i,j)for i,j in pairs if t[i]==t[j])
    rows=[(blocks(t),mask(t)is None)for t in tables()]
    good=[v for v,p in rows if p]
    req=sorted((tuple(sorted(g))for g in good if not any(s<g for s in good)),key=lambda v:(len(v),v))
    demand(len(req)==15 and max(map(len,req))==3 and len(rows)==408,'missing partition')
    for v,p in rows:
        demand(any(set(g)<=v for g in req)==p,'activation is not monotone',v,p)
    return req
@lru_cache(None)
def nonweak():
    out=[]
    for t in tables():
        if mask(t)is not None:continue
        n=max(t)+1
        line=[sum(1<<j for j in range(n)if i!=j and incompatible(t,i,j))for i in range(n)]
        out.append(''.join(map(str,t))+' '+' '.join(map(str,[n]+line)))
    demand(len(out)==370,'lost nonweak axis')
    return out

@lru_cache(None)
def inputs(mixed=False):
    q=restrictions()
    text=data()
    if mixed:text="408\n"+text.split("\n",1)[1]+"\n".join(nonweak())+"\n"
    return (text+str(len(q))+'\n'+''.join(' '.join(map(str,[len(g)]+[v for pair in g for v in pair]))+'\n'for g in q)).encode('ascii')
def build(tmp):
    exe=Path(tmp)/('pairgrid.exe'if os.name=='nt'else'pairgrid')
    core=(REF/'lift'/'grids.cpp').read_text(encoding='utf8')
    demand(core.count('int main(')==1,'grid source drift')
    (Path(tmp)/'grid_core.inc').write_text(core.split('int main(')[0],encoding='utf8',newline='\n')
    cmd=[os.getenv('CXX','g++'),'-O3','-std=c++17','-I',str(Path(tmp).resolve()),str(HERE/'pairgrid.cpp'),'-o',str(exe)]
    if os.name=='nt':cmd.append('-static')
    subprocess.run(cmd,check=True)
    return exe
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as folder:
        p=build(folder)
        if len(sys.argv)!=6:sys.exit("expects K W MODE LEFT RIGHT")
        out=subprocess.run([p,*sys.argv[1:]],input=inputs(sys.argv[3]=='2'))
        sys.exit(out.returncode)
