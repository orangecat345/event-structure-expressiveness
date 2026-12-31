from shapes import *
from holes import layouts,orders
from collections import Counter
def options(q):
    a,b,c,d,e,f,g,o,h,i,j,o,k,o,o,l=q
    for z in [(e,h,k,f,g,i,j,l),(h,e,k,i,j,f,g,l),(b,c,d,f,i,g,j,l),(c,b,d,g,j,f,i,l)]:
        p,r,s,f1,g1,i1,j1,v=z
        if p+s+f1+g1+v<=36:
            u=(p,r,s,g1,f1,j1,i1,v)
            yield min(z,u,key=lambda a:(a[5],a[3],a[6],a))
def key(w):
    e,h,k,f,g,i,j,l=w
    return e+k+f+g+l, e+h, max(i+f,g+j), i, max(h,i,j), w
def inputs(rows):
    a=scores.rooted()[:12]
    need([x.bit_count()for x in a]==[35]+[36]*11)
    table=(H.parent/'evidence'/'representatives.txt').read_text().splitlines()[:15]
    return ('15\n'+'\n'.join(table)+'\n'+f'{len(a)} {len(rows)}\n'+''.join(f'{m:064x}\n'for m in a)+
            ''.join(' '.join(map(str,p))+'\n'for p in rows)).encode()
def cases(n):
    return sorted({min(options(q),key=key)for q in layouts(n)},key=key)
def process(exe,rows):
    a=subprocess.run([str(exe)],input=inputs(rows),capture_output=True,timeout=1800)
    need(not a.returncode,a.stderr[-200:])
    return a.stdout.replace(b'\r\n',b'\n')
def allcases():
    return sorted(set(cases(84)+cases(85)),key=key)
def check():
    groups=allcases()
    good=set()
    costs=[]
    for idx,(t,line)in enumerate(zip(groups,(E/'strips.txt').read_bytes().splitlines(),strict=True)):
        v=line.split()
        need(v[0]==b'S'and int(v[1])==idx and tuple(map(int,v[2:10]))==t)
        z=list(map(int,v[10:20]))
        need(z[0]>=z[1]>0 and min(z)>=0 and z[8]in [0,1] and z[9]==0)
        need((z[1]==z[0] or z[8])and len(v)==20+8*z[8])
        costs.append(z)
        if z[8]:
            a=tuple(int(x,16)for x in v[20:])
            need(tuple(map(int.bit_count,a))==t)
            e,h,k,f,g,i,j,l=a
            r=[(e,f,g,0),(h,i,j,0),(k,0,0,l)]
            from itertools import combinations
            for x,y in combinations(r,2):
                for m,n in combinations(range(4),2):
                    p=x[m]|y[m]|x[n]|y[n]
                    need(all(p&q for q in orders))
            good.add(t)
    counts={}
    for n in (83,84,85):
        got=[list(q)for q in layouts(n)if min(options(q),key=key)in good]
        if n<85:need(not got)
        else:need(got==[[9,6,9,1,6,10,9,0,9,9,6,0,1,0,0,10]])
        counts[n]=[len(list(layouts(n))),len(cases(n)),got]
    return dict(size=counts,groups=len(groups),sums=[sum(q)for q in zip(*costs)],allowed=sorted(good))
