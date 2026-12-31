"""Recreate the finite two-coordinate lemmas.  Both enumerators must finish.

A record contains p, k, activations 0->1 and 1->0, portable scores 0 and 1,
and its multiplicity.  The *two* ordered versions of each record are used.
The counting convention for equal axes is all ordered grid quotients.
"""
from sources import *
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,as_completed
import argparse,hashlib,json,re,subprocess,tempfile
import paired

# K, W, mode (0 weak, 1 weak and no activations, 2 weak x strong),
# portable caps (9 = unrestricted).  Last three are auxiliary results only.
CASES=((24,5,1,9,9),(18,8,0,9,9),(19,6,0,9,9),(21,6,0,1,1),
       (22,7,0,0,0),(11,12,0,9,9),(14,9,0,0,0),(13,9,0,1,1),
       (16,8,2,9,1),(17,8,1,9,9),(19,7,1,9,9),(23,6,1,9,9))
HITS=(0,350176,17681,43442,972,0,0,0,0,0,0,0)
SNAP=HERE/'evidence'/'pairs.json'

def key(c):
    return '_'.join(map(str,c))

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def compile_cpp(tmp,name):
    exe=Path(tmp)/(name+('.exe'if os.name=='nt'else''))
    cmd=[os.getenv('CXX','g++'),'-O3','-std=c++17',str(HERE/(name+'.cpp')),'-o',str(exe)]
    if os.name=='nt':cmd.append('-static')
    subprocess.run(cmd,check=True)
    return exe

def parse(c,raw):
    lines=raw.decode('ascii').splitlines()
    demand(lines and re.fullmatch(r'CENSUS roots=\d+ nodes=\d+ joins=\d+ leaves=\d+ accepted=\d+',lines[-1]),'incomplete',c,raw[-160:])
    stats=list(map(int,re.findall(r'\d+',lines[-1])))
    roots,visits,joins,leaves,hits=stats
    K,W,m,s,t=c
    demand(roots==(14060 if m==2 else 741) and visits>0 and leaves>=hits,'bad completion',c,stats)
    out=[]
    for line in lines[:-1]:
        p,k,u,v,x,y,num=map(int,line.split())
        demand(4<=p<=min(k,W) and 9<=k<=K and num>=1 and 0<=x<=p and 0<=y<=p,'bad row',c,line)
        demand((x<=s or s==9)and(y<=t or t==9),'wrong port',c,line)
        for a in u,v:
            demand(0<=a<=15 and (not(a&8)or a&2),'lost terminal',line)
            demand(not a or (p>=6 and m!=1),'unexpected activation',line)
        out.append([p,k,u,v,x,y,num])
    demand(hits==sum(l[-1]for l in out)==HITS[CASES.index(c)],'changed census',c,stats)
    demand(sorted(set(tuple(q[:-1])for q in out))==[tuple(q[:-1])for q in out],'duplicate/out of order',c)
    return stats,out

def match(data):
    joined={}
    seen={}
    for c in CASES:
        a,first=parse(c,data[0,c])
        b,second=parse(c,data[1,c])
        demand(first==second,'independent census disagrees',c)
        joined[key(c)]={'A':a,'B':b,'rows':first}
        for row in first:
            h=tuple(row[:-1])
            demand(seen.setdefault(h,row[-1])==row[-1],'overlap',h)
    for c in CASES:
        K,W,m,s,t=c
        if m==2:continue
        expected=[list(r)+[n] for r,n in sorted(seen.items())
                  if r[0]<=W and r[1]<=K and (not m or r[2]==r[3]==0)
                  and (s==9 or r[4]<=s) and (t==9 or r[5]<=t)]
        demand(expected==joined[key(c)]['rows'],'missing bucket',c)
    return joined

def stable(snapshot):
    # Check the two sets of completion counters and every frozen row also
    # in the lightweight mode. This is not a proof of the search outputs.
    data={}
    for c in CASES:
        for i,name in enumerate('AB'):
            part=snapshot[key(c)]
            text=''.join(' '.join(map(str,t))+'\n'for t in part['rows'])
            text+='CENSUS roots=%d nodes=%d joins=%d leaves=%d accepted=%d\n'%tuple(part[name])
            data[i,c]=text.encode('ascii')
    demand(snapshot==match(data),'bad frozen table')
    return snapshot

def read():
    return stable(json.loads(SNAP.read_text(encoding='ascii')))

def run_all(jobs):
    demand(1<=jobs<=16)
    with tempfile.TemporaryDirectory()as tmp:
        programs=paired.build(tmp),compile_cpp(tmp,'census')
        data={}
        def run(i,c):
            stdin=paired.inputs(c[2]==2) if i==0 else b''
            r=subprocess.run([programs[i],*map(str,c)],input=stdin,capture_output=True)
            demand(r.returncode==0,'STOP',i,c,r.returncode,r.stdout[-160:],r.stderr[-160:])
            stats,rows=parse(c,r.stdout)
            print('AB'[i],key(c),'nodes',stats[1],'tables',stats[-1],'buckets',len(rows),flush=True)
            return r.stdout
        paired.inputs(False)
        paired.inputs(True)
        with ThreadPoolExecutor(max_workers=jobs)as pool:
            # Expensive jobs first to balance the workers.
            fs={pool.submit(run,i,CASES[j]):(i,CASES[j])
                for j in [3,1,11,2,0,4,5,6,7,8,9,10]for i in [0,1]}
            for f in as_completed(fs):data[fs[f]]=f.result()
    return match(data)

def save(data):
    stable(data)
    text='{\n'+',\n'.join(' "'+k+'":{"A":'+str(d['A'])+',"B":'+str(d['B'])+
           ',"rows":[\n'+',\n'.join('  '+str(t)for t in d['rows'])+']}'for k,d in data.items())+'\n}\n'
    SNAP.parent.mkdir(exist_ok=True)
    SNAP.write_text(text,encoding='ascii',newline='\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true',help='explicitly replace evidence/pairs.json')
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    d=run_all(args.jobs)
    if args.write:save(d)
    demand(d==read(),'rerun differs')
    print('two enumerators,',len(CASES),'checks each, all buckets match',digest(SNAP))
