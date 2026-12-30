"""Rebuild the nine cuts from five events, enumerate all 8-code choices
on legal prefixes, and compare one additional reported permission.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import argparse, json

HERE = Path(__file__).resolve().parent
KEY = 'abuvt'
READ = 'abuvxy'
MUTEX = {frozenset((i,j)) for i in 'ab' for j in 'uvt'} | {frozenset('uv')}


def need(ok):
    if not ok:
        raise ValueError('nine-cut check failed')


def atlas():
    all_sets = [''.join(c) for k in range(6) for c in combinations(KEY,k)
                if not any(z.issubset(c) for z in MUTEX)]
    tab = {c:{} for c in all_sets}
    for s in tab:
        for a in KEY:
            d = ''.join(i for i in KEY if i in s or i==a)
            if a not in s and d in tab:
                tab[s][a] = d
    for d,a in [('ab','r'),('ut','x'),('vt','y')]:
        need(not tab[d])
        tab[d][a] = ''
    need(set(tab)=={'','a','b','ab','u','v','t','ut','vt'})
    return tab


def visible(tab,extra=''):
    return {c:sum(1<<k for k,a in enumerate(READ+extra) if a in steps)
            for c,steps in tab.items()}


def pack(tab,extra=''):
    report = visible(tab,extra)
    names = [c for c in tab if extra or c!='ab']
    witness=[]
    for s,t in combinations(names,2):
        if report[s]==report[t]:
            options=sorted(a for a in tab[s].keys() & tab[t].keys()
                           if report[tab[s][a]] != report[tab[t][a]])
            need(options==['t'])
            witness.append([s,t,options[0]])
    need(witness==[['u','v','t']])
    if extra:
        for s,t in combinations(tab,2):
            need(report[s]!=report[t] or tab[s].keys()==tab[t].keys())
    return dict(positions=names,permissions=report,pairs=len(names)*(len(names)-1)//2,
                needing_a_common_action=witness)


def table(tab,ab,ba):
    # Canonical names are the eight packing representatives. On an
    # unconstrained reset entry we fix the target to the reset code.
    m = {s:dict(steps) for s,steps in tab.items() if s!='ab'}
    m['a']['b']=ab
    m['b']['a']=ba
    m['u']['r']=m['v']['r']=''
    return m


def replay(tab,m):
    out = visible(tab)
    p = {('','')}
    todo = [('','')]
    for c,s in todo:
        need(out[c]==out[s])
        for a,d in tab[c].items():
            step=(d,m[s][a])
            if step not in p:
                p.add(step)
                todo.append(step)
    g = {(c,s) for c in tab for s in m if out[c]==out[s]}
    while True:
        h = {(c,s) for c,s in g if all((d,m[s].get(a)) in g for a,d in tab[c].items())}
        if g==h:
            break
        g=h
    need(p<=g and set(s for _,s in p)==set(m))
    return dict(least=sorted(p),greatest=sorted(g),width=max(Counter(c for c,_ in p).values()))


def experiment():
    tab=atlas()
    packings={k or 'base':pack(tab,k) for k in ('','t','r')}
    machines=[]
    for u,v in product('uv',repeat=2):
        m=table(tab,u,v)
        info=replay(tab,m)
        need(info['width']==1+int(u!=v))
        machines.append(dict(after_ab=u,after_ba=v,updates=m,**info))
    need(len(machines[0]['greatest'])==10 and
         all(m['greatest']==machines[0]['greatest'] for m in machines))
    return dict(conflict=sorted(''.join(sorted(p)) for p in MUTEX),events=list(KEY),observed=list(READ),
                reset='',plant=tab,packings=packings,machines=machines)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--check',action='store_true')
    result=json.dumps(experiment(),indent=2,ensure_ascii=False)+'\n'
    if cli.parse_args().check:
        need((HERE/'evidence/nine.json').read_text(encoding='utf8')==result)
        print('PASS five events, nine cuts, four optimal policies, three report contracts')
    else:
        print(result,end='')
