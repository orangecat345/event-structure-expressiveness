"""The exact zero-obstruction test at M=50^q. Input as for monodromy.py."""
import json,sys
from argparse import ArgumentParser
from pathlib import Path
from itertools import permutations,product
from cycle import Core,START,ALL,E,report,missing,mixed,need
sys.path.insert(1,str(Path(__file__).resolve().parent.parent/'换份作用'))
from monodromy import solve,graph,after

def run(task):
    need(set(task)=={'copies','generators'},'input keys')
    q=task['copies'];gens=task['generators']
    need(type(q)is int and 1<=q<=1000,'1..1000 copies for decimal output')
    m=solve(q,gens);d=m['bad'];B=50**q
    u=q;rot=None
    if d:
        G=graph(q,gens)
        for C in m['components']:
            if 'witness'not in C:continue
            def transport(i,word):
                p=(1,0);j=i
                for letter in word:
                    j,f,_=next(e for e in G[j]if e[2]==letter)
                    p=after(f,p)
                return j,p
            i=C['root'];word=C['witness']
            dest,out=transport(i,word)
            need(dest==i and out[0]==1 and out[1]!=0,'missing rotation')
            active=[j for j in range(q)if transport(j,word)!=(j,(1,0))]
            if rot is None or len(active)<u:
                u=len(active)
                rot=dict(slot=i,word=word,effective_support=active)
    low=B+4*50**(q-u)if d else B
    high=50**(q-d)*54**d
    need((B<low)==(d>0)and low<=high,'obstruction price')
    return dict(copies=q,base=B,kappa_order=3 if d else 1,fits=not d,
                witness=rot,directions=m['direction'],fixed=m['fixed_directions'],
                M=[low,high],bits=[(a-1).bit_length()for a in (low,high)])

def demo(q,twist,cycle=False):
    p=list(range(q))
    if cycle:
        need(q>=4,'three-cycle plus one slot')
        p[:3]=[2,0,1]
    return dict(copies=q,generators=[dict(perm=p,sign=[1]*q,shift=[0]*(q-1)+[twist])])

def canonical(c):
    """Choose the unique full-other-types singleton at residual count k-1."""
    tags=dict(c.S)
    for i,a in c.branches.items():
        mask=3<<(2*missing(i))
        for j in (1,2,3):
            y=(255^mask)|((1<<(2*missing(i)))if j==3 else 0)
            vals=tags[0,y]
            need(len(vals)==1 and next(iter(vals))in (a['W']if j==3 else a['Z']),
                 'not a distinguished singleton')
            tags[mixed(i,j)]=vals
    sup=[set()for _ in c.labels];delta=[{}for _ in c.labels]
    for x in ALL:
        for s in tags[x]:sup[s].add(x)
    for s in c.labels:
        for a in range(12):
            Y=[tags[E[x][a]]for x in sup[s]if a in E[x]]
            if Y:
                poss=set.intersection(*Y)
                need(len(poss)==1,'canonical update')
                delta[s][a]=poss.pop()
    seen={(START,c.init)};todo=list(seen)
    for x,s in todo:
        need(report(x,c.J)==c.out[s],'canonical output')
        for a,y in E[x].items():
            pair=y,delta[s][a]
            if pair not in seen:seen.add(pair);todo.append(pair)
    need(len(seen)==280 and all((x,s)in seen for x in ALL for s in tags[x]),'canonical reachability')
    return sup,delta

def permutation(p,h):
    T=(0,)+tuple(missing(p[missing(i)])for i in (1,2,3))
    R=tuple(2*T[i]+(j^(h>>i&1))for i in range(4)for j in range(2))
    def swap(x,w):return sum(((x>>i)&1)<<j for i,j in enumerate(w))
    reg=[swap(x,p)for x in range(8)]
    point={x:(reg[x[0]],swap(x[1],R))for x in ALL}
    action=R+tuple(8+j for j in p)+(11,)
    return reg,point,action

def check():
    patterns={}
    for J in range(8):
        for o in range(3):
            c=Core(J,o)
            d=Core(0,o).exceptional[0]
            sup,delta=canonical(c)
            labels={frozenset(A):i for i,A in enumerate(sup)}
            need(len(labels)==c.n,'duplicated support')
            patterns[J,d]=(c,sup,delta,labels)
    tests=arrows=0
    for p,h in product(permutations(range(3)),range(16)):
        regs,points,act=permutation(p,h)
        for (J,d),(a,S,D,L) in patterns.items():
            b,U,G,K=patterns[regs[J],p[d]]
            trans=[K[frozenset(points[x]for x in A)]for A in S]
            need(sorted(trans)==b.labels and trans[a.init]==b.init,'bad tag bijection')
            for t in a.labels:
                v=trans[t];e,r,j=a.out[t]
                need(b.out[v]==(regs[e],r,regs[j]),'bad output permutation')
                need({act[w]:trans[l]for w,l in D[t].items()}==G[v],'inequivariant update')
                arrows+=len(D[t])
            tests+=1
    return dict(renamings=96,orientation_interfaces=24,checks=tests,arrows=arrows)
def examples():
    cases=[demo(3,0),demo(3,1),demo(4,0,True),demo(4,1,True),demo(17,1),demo(40,1,True)]
    out=list(map(run,cases))
    need(out[0]['M']==[125000]*2 and out[1]['M']==[135000]*2,'three-copy cost')
    need(out[3]['M']==[6250004,6750000]and out[4]['bits']==[97,97],'word bound')
    return out
if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path,nargs='?')
    a=p.parse_args()
    print(json.dumps(run(json.loads(a.file.read_text('utf-8-sig')))if a.file else examples(),indent=2))
