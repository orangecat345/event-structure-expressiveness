"""Recompute exact inverse images and emit small checkable witnesses."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import sys,json
from translate import (words,alphabet,subsets,diamonds,flat,execute,report,pure,interpret,
                       projection,project,obligations,minimum)
from inverse import as_events,prime,prime_instances,bundle,tables,unfold
from storage import optimum,multistart
from roundtrip import recheck
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'construction'))
from models import populations

ROOT=Path(__file__).resolve().parent


def candidates(L):
    """Exhaust all projection networks for up to three events, without using the cover test."""
    E=alphabet(L)
    sets=list(subsets(E))
    best={}
    for r in range(len(sets)+1):
        for family in combinations(sets,r):
            if set(''.join(family))!=set(E):continue
            H,D=execute(L,family)
            if L!=H:continue
            price=sum(map(len,family))
            best[D]=min(best.get(D,price),price)
    return best


def prime_audit():
    counts=[]
    for n in range(1,5):
        E='abcd'[:n]
        stats=Counter()
        distinct=set()
        for L in prime_instances(E):
            assert L not in distinct
            distinct.add(L)
            covers,conflicts=prime(L)
            pairs={''.join(sorted(p)) for p in covers|conflicts}
            D=diamonds(L)
            R,cols=obligations(L,D)
            reduced={A:set(A)|{p for p in pairs if set(p)<=set(A)} for A in cols}
            price,family=minimum(set(E)|pairs,reduced)
            sol,_=flat(L,D)
            assert sol and sum(map(len,sol))==price
            assert execute(L,family)==(L,D)
            if not conflicts:
                stats['posets']+=1
                expected=sum(max(1,sum(a==e for a,b in covers),sum(b==e for a,b in covers)) for e in E)
                assert expected==price
            stats['prime']+=1
        counts.append(dict(stats))
    return counts


def three():
    families=populations()
    data={}
    stats=Counter()
    for L in sorted(families['Guarded'],key=lambda x:(len(x),sorted(x))):
        D=diamonds(L)
        image=as_events(L,D)
        for key in ('BES','DES','EBES','CDES'):assert image[key]==(L in families[key])
        assert (image['PES'] and alphabet(L)=='abc')==(L in families['PES_live'])
        best=candidates(L)
        k=optimum(L,[])[0]
        for n in range(len(D)+1):
            for marks in combinations(sorted(D),n):
                S=frozenset(marks)
                H,gap=flat(L,S)
                t=pure(L,S)
                if H is not None:
                    assert best[S]==sum(map(len,H)) and not gap
                    assert execute(L,H,True)==execute(L,H)==(L,S)
                else:assert S not in best and gap
                if t:assert interpret(t)==(L,S)
                if t or H is not None:
                    recheck(report(L,S),L,S)
                high=optimum(L,S)[0] if S else k
                assert k<=high and (H is None or high==k)
                tag=('both' if t else 'flat') if H is not None else ('pure' if t else 'neither')
                stats[tag]+=1
                if S==D:data[L]=(tag,high>k)
    rows={}
    for key,F in families.items():
        row=Counter(data[L][0] for L in F)
        gaps=Counter(data[L][0] for L in F if data[L][1])
        if key not in ('PA_delta','CSP_ext'):
            rows[key]={'count':len(F),'targets':dict(sorted(row.items())),'storage_gap':dict(sorted(gaps.items()))}
    assert len(data)==1000 and sum(stats.values())==2369
    return rows,dict(sorted(stats.items()))


def examples():
    sets={'join':['abc','bac'],'Y':['abc','acb','bca'],'either':['abc','acb','bac','bca'],
          'X':['b','dac','cab','cba'],'Z':['b','dab','dba','dbc','dc']}
    out={}
    for name,V in sets.items():
        L=words(V)
        D=diamonds(L)
        item=report(L,D)
        recheck(item,L,D)
        item['maximal']=V
        item['reverse']=as_events(L,D)
        out[name]=item
        if name=='Z':
            manual=unfold('abcd',lambda w,e: (e not in 'ac' or 'd' in w)
                 and not (e=='d' and 'b' in w or e=='b' and 'c' in w
                          or e=='a' and 'c' in w or e=='c' and 'a' in w))
            assert manual==L and item['reverse']['EBES'] and D=={('d','a','b')}
            low,z=optimum(L,[])
            high,y=optimum(L,D)
            assert (low,high)==(3,4)
            assert candidates(L)[D]==item['incidence']==6
            item.update(free=z,strict=y)
    return out


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    rows,stats=three()
    prime_stats=prime_audit()
    data={'three':rows,'marked':stats,'prime':prime_stats,'examples':examples()}
    result=json.dumps(data,indent=2,sort_keys=True)+'\n'
    path=ROOT/'evidence.json'
    if sys.argv[1:]==['--write']:path.write_bytes(result.encode())
    assert result==path.read_text()
    print('Marked contracts',stats)
    print('Prime',prime_stats)
    for k,row in rows.items():print(k,row['count'],row['targets'],row['storage_gap'])
    print('Z: exact incidence 6, blind codes 3 -> 4')
    for k in range(1,65):multistart(k)
    print('Z: checked shared tables k=1..64, M_k=ceil(7k/2)')
