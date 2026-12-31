"""Audit the certificates for the 75-point exclusion. Default verifies the
slices, representatives, pair histograms and degree bounds. --deep regenerates
the searches, including the full group actions in opposite directions.
"""
import sys,json,hashlib,argparse,tempfile,time,subprocess
from itertools import combinations
from collections import Counter
from enumerate36 import E,H,K,L,build,extend_roots,sweep,need,encode
import orbit as O
from pairings import cross
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    lock=K/'evidence'/'checks.json'
    need(sha(lock)=='aa6ecf5284d5489c256cc501fbc37869593fecb6cd64ef6c8e737e3202a03f25')
    return dict(parent=sha(lock),local={p.name:sha(p)for p in H.iterdir()if p.suffix in {'.py','.cpp','.lean'}},
                data={p.name:sha(p)for p in E.iterdir()if p.is_file()and p!=LOCK})
def read(filename):
    rows=(E/filename).read_bytes()
    need(rows.endswith(b'\n')and b'\r'not in rows)
    return rows
def sizes(dic):
    s=Counter();a=Counter()
    for m,q in dic.items():
        n=m.bit_count();s[n]+=1;a[n]+=q
    return {i:[s[i],a[i]]for i in s}
def records(filename):
    a={}
    for line in read(filename).splitlines():
        x,y=line.split()
        t=int(x,16);need(t not in a)
        a[t]=int(y)
    return a
B=tuple(L.boxes(3))
def roots():
    r=records('roots.txt')
    need(read('roots.txt').startswith((K/'evidence'/'representatives.txt').read_bytes()))
    need(sizes(r)=={15:[1,6912],16:[14,432000],17:[309,19865088],18:[13038,1020327168]})
    for m,f in r.items():
        need(0<m<1<<64 and 82944%f==0 and all(b&m for b in B))
    return r
def check_slice(m,root,name):
    # Each group of W lines must come from the S line immediately following it.
    todo=set()
    for t in root:
        w=t.bit_count()
        for r in range(w,19):
            for c in range(10 if r<=16 else 9,1+(m-r)//2):
                for h in combinations(L.bits(t),r-w):
                    todo.add((r,c,t,L.indices(h)))
    n=len(todo);stats=[0]*5;wins=[];z=read(name).decode('ascii')
    for line in z.splitlines():
        a=line.split()
        if a[0]=='W':
            p,q,b,d=[int(x,16)for x in a[1:]]
            seq=[p,q,b,d]
            wt=[x.bit_count()for x in seq]
            need(all(0<x<1<<64 for x in seq)and wt==sorted(wt)and sum(wt)==m)
            # Independently verify six combinations of three-dimensional layers.
            need(all(all((x|y)&box for box in B)for x,y in combinations(seq,2)))
            wins.append((wt[0]+wt[1],wt[2],p|q,p&q))
        else:
            need(a[0]=='S'and len(a)==10)
            key=int(a[1]),int(a[2]),int(a[3],16),int(a[4],16)
            todo.remove(key)
            f=list(map(int,a[5:]))
            need(f[0]>=f[1]>=0 and min(f[2:])>=0 and len(wins)==f[-1])
            need(all(x==key for x in wins))
            for i,q in enumerate(f):stats[i]+=q
            wins=[]
    need(not todo and not wins)
    sub,nraw,drop=O.small(z,m)
    need(stats[-1]==nraw)
    need((n,nraw,drop,len(sub)-1)==({36:(21094,269,196,11),37:(21733,28521,25870,255)}[m]))
    return sub,dict(rows=n,counts=stats,nonminimal=drop)
def catalog():
    root=roots()
    print('3D representatives',sizes(root),flush=True)
    r36,z36=check_slice(36,root,'sweep.txt')
    r37,z37=check_slice(37,root,'sweep37.txt')
    need(records('cores.txt')==r36)
    r=records('covers.txt')
    need(r==r36|r37 and read('covers.txt').startswith(read('cores.txt')))
    need(sizes(r)=={35:[1,165888],36:[11,18247680],37:[255,1231884288]})
    for m,a in r.items():need(O.minimal(m)and O.canonical(m)==(m,a))
    print('minimal 4D representatives',sizes(r),flush=True)
    return list(r),dict(roots=sizes(root),minimal=sizes(r),sweep36=z36,sweep37=z37)

def paired(r):
    a,b=read('cross.txt'),read('packs.txt')
    need(a.startswith(read('pairs.txt')))
    grid=iter([(u,v)for v in range(len(r))for u in range(v+1)])
    hist=Counter();vis=calls=back=0;count=0;failures=Counter()
    for x,y,(u,v)in zip(a.splitlines(),b.splitlines(),grid,strict=True):
        h,t=list(map(int,x.split())),list(map(int,y.split()))
        s,i,j,k,attempt,ok,*tail=h
        low=r[i].bit_count()+r[j].bit_count()-56
        need((s,i,j)==(56,u,v)and len(tail)==22-low and min(tail)>=0)
        need(k==sum(tail)and k<=attempt and ok==0)
        need(t[:4]+t[6:]==h[:4]+tail and t[4]>=t[5]>=0)
        for q,z in enumerate(tail):hist[q]+=z
        vis+=k;calls+=attempt;back+=t[4];count+=1
        if t[5]:failures[i,j]=t[5]
    need((count,vis,calls,back)==(35778,14973731,14984835,15473))
    need(failures=={(1,63):144,(1,244):12})
    gaps=read('gaps.txt').splitlines()
    occurrences=Counter();hard=Counter();profiles=Counter()
    for line in gaps:
        f,i,j,extra,*q=line.split()
        i,j,extra=map(int,(i,j,extra));need(f==b'E'and len(q)==4)
        occurrences[i,j]+=1
        m=sum(int(z,16)<<(64*d)for d,z in enumerate(q))
        need(extra==56-(m|r[j]).bit_count()==4 and (m&r[j]).bit_count()<=21)
        need(O.canonical(m)==O.canonical(r[i]))
        hard[i,j,m]+=1
    need(occurrences==failures and len(hard)==13)
    for (i,j,m),mult in hard.items():
        need(mult==12)
        uncovered=[b for b in O.B if not b&(m^r[j])]
        degree=Counter(p for b in uncovered for p in L.bits(b))
        high=max(degree.values())
        need(4*high<len(uncovered))
        profiles[len(uncovered),high]+=1
    need(profiles=={(108,16):12,(90,12):1})
    print('pair counts match',vis,'residual certificates',profiles,flush=True)
    return dict(tables=count,tried=vis,fill_nodes=calls,spares=hist,pack_fallback_raw=back,
                 pack_open_raw=len(gaps),degree=[[x,y,f]for (x,y),f in sorted(profiles.items())])
def toy():
    # Pointwise proof that the extras fit in the slack. Check all boolean
    # cases, including shared cards in two or three drawers.
    from itertools import product
    for a,b,c,t,u in product([0,1],repeat=5):
        if t>max(a,b)or u>max(a,c):continue
        need(a+b+c>=max(t,u)+max(b,c)*(t==u))
        need(min(t,u)+max(b,c)<=a+b+c)
    T={0,12,13,21,23,31,32};U={0,1,12,20,23,31,33}
    orders=[{10*i+j for i in p for j in q}for p in combinations(range(4),2)for q in combinations(range(4),2)]
    need(all(x&T and x&U for x in orders))
    H=[x for x in orders if not x&(T^U)]
    need(len(H)==3 and any(not x&y for x,y in combinations(H,2))and len(T|U)==10)
    need(2**41<76*2**35<=2**42 and 61*2**40<2**46)
    need(6**40*2**120<2**40*3**120)
def deep(jobs):
    t=time.monotonic()
    print('Regenerating 3D layer list through 18',flush=True)
    table=extend_roots()
    need(table==read('roots.txt'))
    print('Identical 3D list',round(time.monotonic()-t),'s',flush=True)
    with tempfile.TemporaryDirectory()as tmp:
        exe=build('extend',tmp)
        for size,file in ((36,'sweep.txt'),(37,'sweep37.txt')):
            p=sweep(exe,table,tmp,jobs,budget=size)
            need(p==read(file),file)
            print('Identical',file,round(time.monotonic()-t),'s',flush=True)
        data=read('covers.txt')
        for solver,name in [('pairs','cross.txt'),('second','packs.txt')]:
            exe=build(solver,tmp)
            need(cross(exe,data,jobs,56,solver=='second')==read(name),name)
            print('Identical',name,round(time.monotonic()-t),'s',flush=True)
        # Only i=1 has unresolved entries in the freshly regenerated histogram.
        r=subprocess.run([str(exe),'56','1','2','--detail'],input=data,capture_output=True,timeout=3600)
        need(not r.returncode and not r.stderr)
        z=[x for x in r.stdout.splitlines()if x.startswith(b'E ')]
        need(b'\n'.join(z)+b'\n'==read('gaps.txt'))
def run():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--deep',action='store_true')
    a.add_argument('--jobs',type=int,default=3)
    a.add_argument('--write',action='store_true')
    arg=a.parse_args();need(__debug__ and 1<=arg.jobs<=16)
    s=sources()
    if not arg.write:need(json.loads(LOCK.read_bytes())['sources']==s,'digest mismatch')
    toy()
    reps,summary=catalog()
    result=encode(dict(sources=s,summary=summary,cross=paired(reps),lower=76,upper=91,bits40=[42,46]))
    if arg.deep:deep(arg.jobs)
    need(sources()==s,'inputs changed during run')
    if arg.write:LOCK.write_bytes(result)
    need(result==LOCK.read_bytes())
    print('PASS',sha(LOCK),'deep'if arg.deep else'checked supplied tables')
if __name__=='__main__':run()
