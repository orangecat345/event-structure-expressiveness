"""Recheck the archived finite observations without importing Guard or its compiler.

The 15 private module digests are provenance only.  Neither the compiler nor
the original interpreter is executed in this portable path.  Compare fresh
independent enumeration against both tables, and replay the remaining claims.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from pathlib import Path
import hashlib,json,re,sys,os
HERE=Path(__file__).resolve().parent
STAGE=HERE/'第九阶段'
SPECTRUM=STAGE/'事件结构谱分类'
LAB=SPECTRUM/'合成算术上同调'
ADAPT=SPECTRUM/'许可与并发/自适应'
CYCLE=LAB/'循环接口'

sys.path.insert(0, str(CYCLE))
import verify as v
from verify import X, C, need, erase, transport, all_interfaces, encode, digest

def load(path):
    return json.loads(path.read_bytes())

def public_inputs(old):
    declared = {p.relative_to(HERE).as_posix() for p in
                set(CYCLE.glob('*.py')) | set(CYCLE.glob('*.lean')) | v.extra()}
    need(declared == set(old['inputs']), 'input list')
    private = {k for k in declared if k.startswith(('guard_simulator/', '第六阶段/'))}
    need(len(private) == 15 and len(declared) == 35, 'provenance boundary')
    for key in declared - private:
        need(digest(HERE / key) == old['inputs'][key], 'changed ' + key)
    return {k: old['inputs'][k] for k in private}

def edges(e):
    need(not e['disabling'], 'disabling')
    arcs = []
    for b in e['bundles']:
        need(len(b['alternatives']) == 1, 'not a singleton')
        arcs.append((b['alternatives'][0], b['target']))
    need(len(set(arcs)) == len(arcs) == 36, 'causal arcs')
    return set(arcs)

def check_tables(g, w, r, provenance):
    # Derive all legal ideals and moves from singleton bundles directly.
    labels = {e['id']: e['action'] for e in g['ebes']['events']}
    order = list(labels)
    need(len(order) == 16 and w['order'] == order and
         w['source'] == digest(X.SOURCE), 'occurrence index')
    arcs = edges(g['ebes'])
    pred = [sum(1 << order.index(a) for a,b in arcs if b == key) for key in order]
    end = (1 << len(order)) - 1
    queue = [0]
    seen = {0}
    rows = {}
    for z in queue:
        ready = [i for i,m in enumerate(pred) if not (z >> i & 1) and z & m == m]
        need(bool(ready) == (z != end), 'deadlock')
        moves = {}
        for i in ready:
            t = z | (1 << i)
            moves[str(i)] = [t, t != end]
            if t not in seen:
                seen.add(t)
                queue.append(t)
        rows[str(z)] = dict(active=z != end, ready=ready, moves=moves)
    need(encode(rows) == encode(w['rows']), 'ready or step mismatch')
    n = sum(len(x['moves']) for x in rows.values())
    need(len(rows) == 281 and n == 1071, 'unexpected size')
    c = r['contract']
    need(c['source_check'] == 'MATCHED_ONE_ROUND' and c['status'] == 'CANDIDATE'
         and c['rounds'] == 1 and c['processes'] == g['processes'], 'contract')
    match = c['source_to_event']
    revents = r['ebes']['events']
    need(set(match) == set(order) and len(set(match.values())) == len(revents) == 16
         and set(match.values()) == {e['id'] for e in revents}, 'bijection')
    need({(match[a],match[b]) for a,b in arcs} == edges(r['ebes']), 'R-GES causality')
    need(not any(r[key] for key in ('V','nu_0','domains','constant_false_events','ports','channels'))
         and not r['composition']['launches'], 'unexpected effects')
    need(r['guards'] == {i: 'true' for i in match.values()} and
         set(r['updates']) == set(match.values()), 'guards and updates')
    inv = {b:a for a,b in match.items()}
    for e in revents:
        i = e['id']
        need(e['label'] == labels[inv[i]] and e['role'] == 'action'
             and e['process_group'] == g['name'], 'action identity')
        need(not any(r['updates'][i][k] for k in ('reads','writes','D_e','P_e')), 'effect')
    exit_ids = [[match[k] for k in group] for group in g['exit_clauses']]
    need(r['composition']['restart_rules'] == [
         dict(process=g['name'], restart=False, exit_clauses=exit_ids)], 'restart')
    steps = list(X.horizon.causal(g)[0])
    z = 0
    for event in steps:
        z = rows[str(z)]['moves'][str(order.index(event))][0]
    need(z == end and not rows[str(z)]['active'], 'incomplete run')
    source = {k:h for k,h in provenance.items()
              if k.startswith('第六阶段/') and not k.endswith('/mc_engine.py')}
    need(len(source) == 4, 'placement metadata')
    return dict(status=c['status'], roles=Counter(e['role'] for e in revents),
                linear_execution=steps, edge_count=len(arcs), source=source), len(order)*len(rows)

def audit_snapshot(g, provenance):
    w = load(HERE/'evidence/triangle.readiness.json')
    r = load(HERE/'evidence/triangle.rges.json')
    info = X.replay(g, False)
    placed, queries = check_tables(g, w, r, provenance)
    w1 = deepcopy(w)
    w1['rows']['0']['ready'].pop()
    v.reject(check_tables, g, w1, r, provenance)
    r1 = deepcopy(r)
    r1['ebes']['events'][0]['label'] = 'bad'
    v.reject(check_tables, g, w, r1, provenance)
    info['v3_placement'] = placed
    info['occurrence']['v3_queries'] = queries
    print('SNAPSHOT verified 281 ideals, 1071 steps, 4496 readiness entries, 36 arcs. '
          '15 private digests retained as provenance only.', flush=True)
    return info

# Same checks as verify.full(), except for the explicit snapshot boundary.
def public_full(provenance):
    z={}
    print('CHECK generated GES and marked graph',flush=True)
    g=json.loads(X.SOURCE.read_bytes())
    need(g==X.generate(),'frozen source')
    z['source']=audit_snapshot(g, provenance)
    for seed in (5,22,83,1429):
        q=X.replay(X.generate(seed=seed),False)
        need(q['history']==z['source']['history'] and q['erased']==z['source']['erased'],'role permutation')
    z['rename_seeds']=[5,22,83,1429]
    for J in (0,1,3,7):
        a=C.powers_report(22,J)
        z['powers_%d'%J]=a
        n=7+2*J.bit_count()
        pairs=transport.powers_report(22)
        # Independent lower bound on every product slice with exactly k
        # live copies. Reconstruct coefficients by multiplying polynomials.
        coef=[1]
        for i,w in enumerate(a):
            h=[0]*(len(coef)+1)
            for j,m in enumerate(coef):h[j]+=n*m;h[j+1]+=m
            coef=h
            for t in ('history','erased'):
                want=[h[0]+sum(c*v[t]['states'][j] for c,v in zip(h[1:],pairs))for j in (0,1)]
                need(want==w[t]['states'],'binomial bounds')
    print('CHECK 43 and 45, product multiplier',flush=True)
    z['dual']=C.order.dual()
    z['lrat']=erase.negatives(core=True,verbose=True)
    z['whole']=transport.check()
    print('CHECK all cyclic contracts',flush=True)
    z['cycle']=all_interfaces()
    return z

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true')
    args = parser.parse_args()
    leaf = CYCLE/'verified.json'
    old = load(leaf)
    provenance = public_inputs(old)
    smoke = v.smoke()
    if args.quick:
        g = load(X.SOURCE)
        need(g == X.generate(), 'frozen source')
        need(encode(audit_snapshot(g, provenance)) == encode(old['extended']['source']), 'snapshot')
        proof, extended = old['lean'], old['extended']
    else:
        proof = v.lean(v.modules())
        extended = public_full(provenance)
    need(provenance == public_inputs(old), 'provenance changed')
    actual = dict(inputs=old['inputs'], lean=proof, smoke=smoke, extended=extended,
                  extended_sha256=digest(encode(extended)))
    need(encode(actual) == leaf.read_bytes(), 'original certificate mismatch')
    print('PASS', 'QUICK' if args.quick else 'FULL', 'snapshot 20 public inputs', digest(leaf))

if __name__ == '__main__':
    main()
