"""Use the inverse group action for an independent audit of s=57.
Orientations not certified by a short packing or a mass bound are saved.
"""
from survey import *
from collections import Counter
def replay(exe,jobs):
    data=(F/'evidence'/'covers.txt').read_bytes()
    table=[[]for _ in range(len(data.splitlines()))]
    def one(i):
        v=subprocess.run([str(exe),'57',str(i),str(i+1),'--detail'],input=data,capture_output=True,timeout=14400)
        need(v.returncode==0 and not v.stderr,v.stderr[-500:])
        return v.stdout.splitlines()
    lines=[];t=time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
        for i,rows in enumerate(pool.map(one,range(len(table)))):
            for l in rows:
                if l.startswith(b'E '):lines.append(l+b'\n')
                else:
                    s,a,j=map(int,l.split()[:3])
                    need(s==57 and i==a and j>=i and len(table[j])==i)
                    table[j].append(l+b'\n')
            if i%20==0:print(i,'unresolved',len(lines),'elapsed',round(time.monotonic()-t),flush=True)
    out=b''.join(b''.join(a)for a in table)
    return out,b''.join(lines)
def check(out,lines):
    ref=(E/'pairs57.txt').read_bytes()
    a=b=c=0;total=0;bad={}
    for r,s in zip(ref.splitlines(),out.splitlines(),strict=True):
        x=list(map(int,r.split()));y=list(map(int,s.split()))
        need(y[:4]==x[:4]and x[5]==0 and x[6:]==y[6:])
        a+=x[3];b+=y[4];c+=y[5];total+=1
        if y[5]:bad[tuple(y[1:3])]=y[5]
    h=Counter()
    for l in lines.splitlines():
        p=l.split();need(p[0]==b'E')
        h[int(p[1]),int(p[2])]+=1
    need(h==bad and sum(h.values())==c and total==35778 and a==29285018)
    print('inverse check',a,b,c,len(h),len(lines),flush=True)
    return [a,b,c,len(h)]
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as tmp:
        exe=compile_cpp('dual57',tmp)
        a,b=replay(exe,int(sys.argv[1]))
        check(a,b)
        (E/'dual57.txt').write_bytes(a)
        (E/'extra57.txt.xz').write_bytes(lzma.compress(b))
