"""Re-evaluate the actual two-input CHP/GES snapshot, then explicitly change
the port observation. This is a deliberately small interpreter for this one
source fragment, not a general CHP compiler or timing simulator.
"""
import json,hashlib,re,sys
from pathlib import Path
from itertools import product
from join import need
from enumerate_cells import partitions
BASE=Path(__file__).resolve().parent
ORIG=BASE.parents[1]/'两路WaitMerge闭环'/'model'
BIND=BASE/'evidence'/'intent.json'
def extract():
    contents={n:(ORIG/n).read_bytes()for n in ('intent.chp','source.ges.json','roles.json')}
    role=json.loads(contents['roles.json'])
    return dict(sha256={n:hashlib.sha256(b).hexdigest()for n,b in contents.items()},
        source=contents['intent.chp'].decode('utf8'),ges=json.loads(contents['source.ges.json']),
        matrix=role['projection']['matrix'],values=role['projection']['rows'],selector=role['selected_data'])
def check_binding(compare=False):
    t=json.loads(BIND.read_bytes())
    if compare:need(t==extract(),'source has changed')
    g=t['ges'];e=g['ebes']
    need(t['source'].strip()==g['normalization']['decomposed_chp'].strip())
    need(re.sub(r'\s+','',t['source'].split('process')[-1])=='Project=*[(I?(x)*J?(y));O!(x)]')
    need(g['ports']=={'I':['in','word',1],'J':['in','word',1],'O':['out','word',1]})
    need(e['disabling']==[]and g['choices']==[]and g['processes'][0]['restart'])
    events=e['events'];ids={q['id']for q in events}
    need(len(events)==len(ids)==4 and set(g['guards'])==ids and all(v is True for v in g['guards'].values()))
    role={q['id']:q.get('channel','barrier')for q in events}
    need({role[q['id']]:q['label']for q in events}==dict(I='recv',J='recv',O='send',barrier='barrier'))
    pre={i:[]for i in ids}
    for rule in e['bundles']:pre[rule['target']].append(set(rule['alternatives']))
    transitions=[];values=[]
    for x,y in product([0,1],repeat=2):
        data=g['nu_0']|{'I.payload':x,'J.payload':y}
        front=[(frozenset(),data)];seen={};links=set()
        while front:
            s,d=front.pop()
            if s in seen:need(seen[s]==d);continue
            seen[s]=d
            for i in ids-s:
                if not all(a&s for a in pre[i]):continue
                d2=d|{k:d[v['var']]for k,v in g['updates'][i].items()}
                u=s|{i}
                links.add((s,i,u));front.append((u,d2))
        need(len(seen)==6 and len(links)==6)
        # Hide the barrier, retaining the distinction between both received
        # and O consumed. Add a return as a port-level operation.
        def cut(s):
            return sum({'I':1,'J':2,'barrier':0,'O':4}[role[i]]for i in s)
        masks=sorted({cut(s)for s in seen})
        need(masks==[0,1,2,3,7])
        a=[[-1]*4 for _ in masks]
        for s,i,u in links:
            if role[i]=='barrier':need(cut(s)==cut(u));continue
            j='IJO'.index(role[i]);a[masks.index(cut(s))][j]=masks.index(cut(u))
        a[4][3]=0
        need(a==t['matrix'])
        transitions.append(len(links))
        z=seen[frozenset(ids)]['O.payload'];values.append([x,y,z])
    selection=[i for i in (0,1)if all(p[2]==p[i]for p in values)]
    need(selection==[t['selector']]==[0]and values==t['values'])
    return dict(matrix=t['matrix'],payload=values,source_edges=sum(transitions),selector=selection)
def controller(q,mode):
    """q=1 counts control under external retention. q>=2 charges I payload.
    The ordinary waiting lamp reports receipt through the common return.
    'monitor' includes every legality decision, including F and B.
    """
    need(q>=1 and mode in ('atomic','wait','monitor','through'))
    short=mode=='atomic'
    empty=('E',None);other=('J',None)
    states=[empty,other]+[('I',i)for i in range(q)]
    if not short:states+=[('R',i)for i in range(q)]
    states+=[('S',i) for i in range(q)]if mode=='through'else[('S',None)]
    def line(s):
        m,x=s;d={}
        def ready(y):
            if short:return y,('S',None)
            return None,('R',y)
        if m in ('E','J'):
            for i in range(q):
                d['I'+str(i)]=ready(i)if m=='J'else (None,('I',i))
        if m in ('E','I'):d['J']=ready(x)if m=='I'else(None,other)
        if m=='R':d['F']=(x,('S',x if mode=='through'else None))
        if m=='S':d['B']=(None,empty)
        lamp=None
        if mode=='wait':lamp=m in ('R','S')
        if mode in ('monitor','through'):lamp=tuple(d)
        if mode=='through'and m=='S':lamp=lamp,x
        return lamp,d
    return states,{s:line(s)for s in states}
def quotient(states,grid,p):
    seen={};keys={}
    for s,z in zip(states,p,strict=True):
        lamp,arcs=grid[s]
        if seen.setdefault(z,lamp)!=lamp:return False
        for a,(out,u) in arcs.items():
            w=(out,p[states.index(u)])
            if keys.setdefault((z,a),w)!=w:return False
    return True
def smallest(q,mode):
    states,d=controller(q,mode)
    best=len(states);ways=0;one=None;count=0
    for p in partitions(len(states)):
        count+=1
        k=max(p)+1
        if k<=best and quotient(states,d,p):
            if k<best:ways=0;best=k
            ways+=1;one=p
    need(one is not None)
    return dict(rows=states,table=one,price=best,ways=ways,checked_partitions=count)
def check():
    rows={}
    for q in (1,2):
        target={'atomic':1+q,'wait':1+2*q,'monitor':3+2*q,'through':2+3*q}
        for mode,k in target.items():
            v=smallest(q,mode);need(v['price']==k,q,mode,v)
            rows[f'{mode}-{q}']=v
    return rows
if __name__=='__main__':
    print(check_binding('--compare'in sys.argv))
    for name,row in check().items():print(name,row['price'],row['ways'],row['table'])
