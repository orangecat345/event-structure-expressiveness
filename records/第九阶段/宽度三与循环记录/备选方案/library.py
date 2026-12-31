"""A menu of designs prepared before deployment. No simulator or PDK needed.
Run 'python -B library.py' for the tables. No interpolation between grid points.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from decimal import Decimal
import argparse,json

HERE=Path(__file__).resolve().parent
UP=HERE.parent/'时差观察'/'一皮秒'/'evidence'
E=HERE/'evidence'
def need(test,*msg):
    if not test:raise ValueError(*msg or ('mismatch in finite case study',))

def encode(obj):
    return (json.dumps(obj,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()

QUOTE=json.loads((UP/'quotes.json').read_bytes())
C={int(k):v for k,v in QUOTE['columns'].items() if 'fifo_failure'in v}
PRICE={i:F(v['area'])for i,v in C.items()}
DATA={i:(v['old_checks']['margin'],v.get('fifo_fire'))for i,v in C.items()}
TABLE=(3,6,12,13)
REQUESTS={
 '01':(181,20, 9,0), '02':(181,71,12,0), '03':(181,71,13,40),
 '12':(180,20,12,0), '13':(180,20,13,40), '23':(181,72,13,0),
}
def names(L):return [C[i]['name']for i in L]

def eligible(family,p,d,B=None,M=None,L=None):
    if family not in ('both','plus_replay'):raise ValueError('family')
    w=QUOTE['width'].index(p)
    z=QUOTE['change'].index(d)
    r=QUOTE['prices'][family][w][z]
    ok=[]
    for i,v in C.items():
        h=v['old_checks']
        if not v['nominal']or v['fifo_failure']or h['terminal']or h['stream']or h['stream_violations']:continue
        if family=='plus_replay' and v['match_failure']:continue
        if not v['rows'][w]['bad'][z]:ok.append(i)
    ok.sort(key=lambda i:(PRICE[i],i))
    need(ok==r['valid'])
    need([i for i in ok if PRICE[i]==PRICE[ok[0]]]==r['min_area'])
    return tuple(i for i in ok if (B is None or PRICE[i]<=F(str(B)))
                 and(M is None or DATA[i][0]>=M) and(L is None or DATA[i][1]<=L))

def contracts(families):
    out={}
    for f in families:
        for w in QUOTE['width']:
            for d in QUOTE['change']:
                t=eligible(f,w,d)
                if t:out[f,w,d]=t
    return out

def reduce(T):
    types={frozenset(t)for t in T.values()}
    return sorted((sorted(u)for u in types if not any(v<u for v in types)),key=lambda z:(len(z),z))

def minimax(T):
    """Minimise the worst RELATIVE ratio or worst ABSOLUTE excess,
    over price-aware selectors given a single library of at most k variants.
    """
    pool=sorted({i for t in T.values()for i in t})
    mandatory=sorted({t[0]for t in T.values()})
    need(all(len(t)==1 or PRICE[t[0]]<PRICE[t[1]]for t in T.values()))
    # One representative suffices when multiple requests have the same valid set.
    keys=list(dict.fromkeys(T.values()))
    rep={t:next(k for k,z in T.items()if z==t)for t in keys}
    ceilings=[]
    for k in range(1,len(mandatory)+1):
        feasible=[]
        for q in range(1,k+1):
            for L in combinations(pool,q):
                chosen=[next((u for u in t if u in L),None)for t in keys]
                if None in chosen:continue
                stats=[]
                for h in ('ratio','extra'):
                    vals={t:PRICE[x]/PRICE[t[0]] if h=='ratio'else PRICE[x]-PRICE[t[0]]
                              for t,x in zip(keys,chosen)}
                    worst=max(vals,key=vals.get)
                    stats.append((vals[worst],rep[worst],chosen[keys.index(worst)]))
                feasible.append((L,*stats))
        item={'capacity':k,'feasible':len(feasible)}
        if feasible:
            for j,h in enumerate(('ratio','extra'),1):
                low=min(z[j][0]for z in feasible)
                best=[dict(columns=z[0],example=z[j][1],selected=z[j][2])for z in feasible if z[j][0]==low]
                item[h]=dict(value=str(low),attainers=best)
        ceilings.append(item)
    return dict(feasible=len(T),pool=pool,requirements=len(keys),minimal=reduce(T),
                necessary_for_exact=mandatory,prices=ceilings)

def six():
    pairs={}
    for code,data in REQUESTS.items():
        v=eligible('both',*data)
        need(v==tuple(TABLE[int(i)]for i in code),code,v)
        pairs[code]=dict(P=data[0],D=data[1],B=data[2],M=data[3],columns=v,names=names(v))
    support={tuple(v['columns'])for v in pairs.values()}
    need(support==set(combinations(TABLE,2)))
    return pairs

def run():
    need(sorted(C)==[0,1,2,3,6,12,13,16])
    t=contracts(['both']);u=contracts(['plus_replay'])
    opt={k:minimax(g)for k,g in (('both',t),('plus_replay',u),('joint',t|u))}
    need(len(t)==168 and len(u)==47)
    need([r['ratio']['value']for r in opt['both']['prices']]==['133/32','133/81','91/64','7/5','1'])
    need(opt['both']['necessary_for_exact']==[2,3,6,12,16])
    need(eligible('both',181,72,None,40,500)==(13,))
    need(not eligible('both',181,74,None,40,1000))
    return dict(catalogues=opt,pairs=six(),lane_names=names(TABLE),columns={
        str(i):dict(name=v['name'],area=v['area'],margin=DATA[i][0],fifo_max=DATA[i][1],
        replay_failures=v['match_failure'],eligible_base=v['joint_class'])for i,v in C.items()})

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--family',choices=('both','plus_replay'),default='both')
    p.add_argument('--contract',nargs=2,type=int,metavar=('P','D'))
    p.add_argument('--area',type=Decimal)
    p.add_argument('--margin',type=int)
    p.add_argument('--lag',type=int)
    a=p.parse_args()
    if a.contract:
        r=eligible(a.family,*a.contract,a.area,a.margin,a.lag)
        print(names(r))
    else:
        info=run()
        print('0..3',info['lane_names'])
        for k,row in info['catalogues'].items():
            print(k,row['minimal'],row['feasible'],row['requirements'])
            for f in row['prices']:
                print(f['capacity'],[(m,f[m]['value'],[t['columns']for t in f[m]['attainers']])
                                      for m in ('ratio','extra')if m in f])
        for k,v in info['pairs'].items():print(k,v['P'],v['D'],v['B'],v['M'],v['columns'])
