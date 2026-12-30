"""Inspect each successor allowed by a fixed certificate on two exact controller tables.

The relation is computed by greatest fixed point. Reachability is recomputed
separately. This module never imports the private workbench.
"""
from collections import defaultdict, Counter
from copy import deepcopy
from itertools import product
from pathlib import Path
import argparse, hashlib, json
from audit import example, audit
from design import EVENTS, ROOT, follow, oracle, require, walk, explore

HERE = Path(__file__).resolve().parent


def cuts():
    x = {ROOT:oracle(ROOT)}
    todo = [ROOT]
    for c in todo:
        for d in x[c][1].values():
            if d not in x:
                x[d] = oracle(d)
                todo.append(d)
    return x


def greatest(m, world):
    # In the absence of tau, a required move must have a defined successor.
    rows = m['table']
    r = {(c,i) for c,(v,_) in world.items() for i,row in enumerate(rows) if row['out']==v}
    sizes = [len(r)]
    while True:
        z = {(c,i) for c,i in r if all((d,rows[i]['next'][EVENTS.index(a)]) in r
                                       for a,d in world[c][1].items())}
        if z==r:
            break
        r=z
        sizes.append(len(z))
    require((ROOT,m['start']) in r,'no certificate from reset')
    return r,sizes


def choices(m, world, rel):
    # Only entries with some use in rel are included. The others stay fixed.
    codes = defaultdict(set)
    targets = defaultdict(set)
    for c,i in rel:
        codes[c].add(i)
        for a,d in world[c][1].items():
            targets[i,a].add(d)
    options = {}
    for k in sorted(targets):
        values = set.intersection(*(codes[d] for d in targets[k]))
        require(follow(m,*k) in values,'original move outside certificate')
        options[k] = sorted(values)
    return options


def row_summary(name,world):
    m = example(name)
    rel,sizes = greatest(m,world)
    table = choices(m,world,rel)
    free = {k:l for k,l in table.items() if len(l)>1}
    variants = []
    for selected in product(*free.values()):
        v = deepcopy(m)
        for (i,a),j in zip(free,selected):
            v['table'][i]['next'][EVENTS.index(a)] = j
        actual,_ = greatest(v,world)
        require(actual == rel,'greatest relation changed')
        p = explore(v)
        check = audit(v,dump=True)
        r = set(p['paths'])
        require(r<=rel and r=={((x,y),i) for x,y,i in check['certificate']},'least relation')
        require(len(p['by_code'])==len(m['table']),'unused code')
        multi = sorted(c for c,n in Counter(x for x,_ in rel).items() if n>1)
        examples = [[list(c),i,p['paths'][c,i]] for c,i in sorted(r) if c in multi]
        for c,i,h in examples:
            require(walk(v,h)==(tuple(c),i),'witness')
        variants.append(dict(targets=list(selected), stats=p['stats'],
                             excess=sorted(rel-r), at_nonfunctional_cuts=examples))
    # Save the relation, not just its size, for external read-back.
    triples = sorted([x,y,i] for (x,y),i in rel)
    return dict(rows=len(m['table']), max_pairs=len(rel), descent=sizes, constrained=len(table),
                free=[[i,a,v] for (i,a),v in free.items()], variants=variants,
                greatest=triples, sha256=hashlib.sha256(json.dumps(triples,separators=(',',':')).encode()).hexdigest())


def experiment():
    w = cuts()
    h = row_summary('history',w)
    e = row_summary('erased',w)
    require(len(w)==272 and h['max_pairs']==280 and e['max_pairs']==273, 'relation sizes')
    require(h['constrained']==309 and not h['free'], '50-row obligations')
    require(e['constrained']==321 and e['free']==[[44,'a0',[11,18]],[44,'a1',[11,18]]],
            '52-row obligations')
    require([v['stats']['width'] for v in e['variants']]==[1,2,2,2],'width')
    require(e['variants'][0]['excess']==[((0,240),18)] and
            all(not v['excess'] for v in e['variants'][1:]),'excess pair')
    return dict(history=h, erased=e)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    result=json.dumps(experiment(),indent=2,ensure_ascii=False)+'\n'
    if parser.parse_args().check:
        require(result==(HERE/'evidence/relations.json').read_text(encoding='utf8'),'relation report')
        print('PASS all allowed targets, 4 identical greatest relations, widths 1,2,2,2')
    else:
        print(result,end='')
