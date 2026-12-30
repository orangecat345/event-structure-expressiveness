"""Second integer replay, with cut terms recovered from actual identity masks.
No search or optimization library is required.
"""
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
from certificate import need
import certificate as cert

def independent():
    raw=(Path(__file__).parent/'return43.txt').read_text('ascii').splitlines()
    scale=int(raw[0]);tot=0
    groups=Counter();identity=Counter()
    cases=points=0
    def physical(s,k):
        return sum((0 if x=='0' else 3 if x=='2' else (1 if not (k>>i)&1 else 2))<<(2*i)
                   for i,x in enumerate(s))
    def see(u):
        y=0
        for i,b in enumerate((7,7,3,3,5,5,6,6)):
            if u&(1<<i):y|=b
        return y
    def row(u):return ''.join(str(((u>>(2*i))&3).bit_count())for i in range(4))
    score=list(map(see,range(256)))
    for k in range(16):
        codes=sorted(set(physical(row(u),k)for u in range(256)))
        compat={s:[t for t in codes if s<t and score[s&~t]==score[t&~s]]for s in codes}
        cliques=[]
        for s in codes:
            cliques.append((s,))
            for t in compat[s]:
                cliques.append((s,t))
                cliques.extend((s,t,u)for u in compat[t]if u in compat[s])
        need(len(cliques)==1015 and all(len(set(x&3 for x in c))==len(c)for c in cliques),
             'physical clique generation')
        face=Counter()
        for c in cliques:
            if len(c)>1:
                for x in c:
                    for y in compat[x]:
                        if y not in c and all(score[y&~z]==score[z&~y]for z in c):
                            need(len(c)==2,'possible larger support')
        idmap={tuple(sorted(row(x)for x in c)):frozenset(c)for c in cliques}
        options={s:[]for s in codes}
        for a,b in idmap.items():
            for s in b:options[s].append((a,b))
        def incidence(i,base):
            if i<0:return {n for n,m in options[base]}
            # Reconstruct the flipped chart by swapping actual identities in this type.
            bit=1<<(2*i+(k>>i&1))
            def flipped(s):return s^(3<<(2*i))if s>>(2*i)&3 in (1,2)else s
            dest=flipped(base^bit)
            need(base&bit and dest in options,'not a chart update')
            left=set();right=set()
            for n,M in options[base]:
                if n not in excepted:
                    left.add(n);continue
                survivors={flipped(x^bit)for x in M if x&bit}
                right.update(v for v,U in options[dest]if survivors<=U)
            need(not left&right,'unexpected duplicate term')
            return left|right
        for p in permutations((1,2,3)):
            inv=(0,)+p
            def turn(a):return ''.join(a[j]for j in inv)
            for data in raw[1:]:
                w,x,t,*other=data.split();w=int(w)
                i=-1 if int(t)<0 else inv.index(int(t))
                excepted={tuple(sorted(map(turn,z.split('/'))))for z in other}
                base=physical(turn(x),k)
                need(w>0 and len(other)==len(excepted)and
                     excepted<={n for n,M in options[base]},'bad exceptional cluster')
                tot+=w;cases+=1
                if i<0:identity[turn(x)]+=w
                for key in incidence(i,base):
                    groups[key]+=w;face[key]+=w;points+=1
        need(max(face.values())==6*scale,'rotated capacity')
    _,_,_,W,I=cert.audit()
    need(tot==16*6*43*scale and groups==Counter({tuple(cert.name(c).split('/')):16*w
         for c,w in W.items()})and identity==Counter({cert.name((x,)):16*w for x,w in I.items()}),
         'two integer replays disagree')
    need(identity['0000']==16*6*scale,'reset price')
    return dict(replays=cases,incidences=points,scale=16*6*scale,required=tot,
                strict_count=1015-sum(w==16*6*scale for w in groups.values()))
def reject():
    raw=cert.data()
    tests=[[str(int(raw[0])+1)]+raw[1:],raw[:-1],raw+[raw[1]],
           [raw[0],'0 0000 -1']+raw[2:],[raw[0],'1 0000 2']+raw[2:],
           [raw[0],'1 0000 -1 0000']+raw[2:],[raw[0],'1 2000 0 1111']+raw[2:]]
    for v in tests:
        try:cert.audit(v)
        except ValueError:continue
        raise ValueError('accepted a defective bill')
    return len(tests)
if __name__=='__main__':print(independent(),reject())
