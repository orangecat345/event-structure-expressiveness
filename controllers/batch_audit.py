"""Check all mutation verdicts again by propagating sets of mutant indices.

No model or traversal code is shared with design.py and faults.py. The
record supplies the named dependency sets and the two candidate row tables.
"""
from pathlib import Path
from collections import defaultdict
import argparse, hashlib, json

HERE = Path(__file__).resolve().parent
RECORD = HERE/'第九阶段'/'事件结构谱分类'/'合成算术上同调'/'循环接口'/'verified.json'


def check(test):
    if not test:
        raise ValueError('inconsistent batch')


def physical(fold):
    labels = fold['labels']
    ts = set(labels[:3])
    blocked = {k:{labels[i] for i in range(3) if b & (1<<i)}
               for k,b in zip(labels[4:], fold['supports'])}
    order = [(frozenset(),frozenset())]
    idx = {order[0]:0}
    dist = [0]
    rows = []
    for state in order:
        x, y = state
        ready = ts.difference(x, *(blocked[t] for t in y))
        permit = x == ts and not y
        out = [sum(2**labels.index(i) for i in ready), int(permit), 0, 0]
        nxt = {i:(x|{i}, y) for i in ready}
        if permit:
            nxt[labels[3]] = (frozenset(), frozenset(blocked))
        nxt.update({t:(x,y-{t}) for t in y})
        row = {}
        for event in labels:
            if event not in nxt:
                continue
            d = nxt[event]
            if d not in idx:
                idx[d] = len(order)
                order.append(d)
                dist.append(dist[idx[state]]+1)
            row[labels.index(event)] = idx[d]
        rows.append((out,row))
    check(len(rows)==272 and sum(len(r) for _,r in rows)==1058)
    return rows, dist


def trials(rows, m):
    # Identify the domain with legal witnesses on the unmodified product.
    stack = [(0,m['start'])]
    done, entries = set(),set()
    while stack:
        c, i = stack.pop()
        if (c,i) in done:
            continue
        done.add((c,i))
        check(m['table'][i]['out']==rows[c][0])
        for a, d in rows[c][1].items():
            entries.add((i,a))
            j = m['table'][i]['next'][a]
            check(j is not None)
            stack.append((d,j))
    return [(i,a,j) for i,a in sorted(entries) for j in range(len(m['table']))
            if m['table'][i]['next'][a]!=j]


def tree(rows, reverse):
    queue = [0]
    seen = {0}
    chosen = set()
    for c in queue:
        for a, d in sorted(rows[c][1].items(), reverse=reverse):
            if d not in seen:
                seen.add(d)
                queue.append(d)
                chosen.add((c,a))
    check(len(chosen) == len(rows)-1)
    return chosen


def propagate(rows, m, cases, chosen=None, shortest=None):
    # An integer bit at position r denotes exactly the r-th replacement.
    # At each pair, send an index on its substituted edge or on the old edge.
    change = defaultdict(int)
    offset = {}
    for k,(s,a,d) in enumerate(cases):
        change[s,a] |= 1 << k
        offset[k] = d
    all_ids = (1 << len(cases))-1
    active = {(0, m['start']):all_ids}
    known = defaultdict(int, active)
    bad = 0
    by_depth = []
    while active:
        nxt = defaultdict(int)
        for (c,s), mask in active.items():
            mask &= ~bad
            if not mask:
                continue
            check(rows[c][0] == m['table'][s]['out'])
            for a,d in rows[c][1].items():
                regular = m['table'][s]['next'][a]
                unusual = mask & change.get((s,a),0)
                dests = [(regular, mask ^ unusual)]
                while unusual:
                    bit = unusual & -unusual
                    dests.append((offset[bit.bit_length()-1],bit))
                    unusual ^= bit
                for j,z in dests:
                    if not z:
                        continue
                    if j is None or m['table'][j]['out'] != rows[d][0]:
                        bad |= z
                        continue
                    if chosen is not None and (c,a) not in chosen:
                        continue
                    if shortest is not None and shortest[d]!=shortest[c]+1:
                        continue
                    novel = z & ~known[d,j]
                    if novel:
                        nxt[d,j] |= novel
                        known[d,j] |= novel
        active = nxt
        by_depth.append(bad.bit_count())
    return all_ids ^ bad, by_depth


def reproduce(record, key, saved):
    fold = record['extended']['source']['fold']
    rows, dist = physical(fold)
    m = record['smoke']['examples'][key]['test']['machine']
    check(fold['labels']==m['actions'])
    cases = trials(rows,m)
    accepted, cumulative = propagate(rows,m,cases)
    forward = propagate(rows,m,cases,chosen=tree(rows,False))[0]
    backward = propagate(rows,m,cases,chosen=tree(rows,True))[0]
    shortest = propagate(rows,m,cases,shortest=dist)[0]
    check(not (accepted & ~shortest or shortest & ~(forward & backward)))
    x,y = forward ^ accepted, backward ^ accepted
    h = hashlib.sha256()
    for k, (s,a,j) in enumerate(cases):
        h.update(bytes([s,a,j, (accepted>>k)&1, (x>>k)&1, (y>>k)&1]))
    check(h.hexdigest() == saved['decisions'])
    check(x.bit_count()==saved['missed']['ascending'] and y.bit_count()==saved['missed']['descending'])
    check((x&y).bit_count()==saved['counts']['missed_by_both'])
    check(accepted.bit_count()==saved['counts']['paired_pass'])
    first = [v-u for u,v in zip([0]+cumulative,cumulative)]
    while first and not first[-1]:
        first.pop()
    missed = shortest ^ accepted
    return dict(trials=len(cases), exact_pass=accepted.bit_count(), decisions=h.hexdigest(),
                first_failure_by_length={str(k):n for k,n in enumerate(first,1) if n},
                shortest_prefix_then_one_missed=missed.bit_count(),
                one_missed=list(cases[(missed & -missed).bit_length()-1]) if missed else None)


def experiment():
    record = json.loads(RECORD.read_bytes())
    saved = json.loads((HERE/'evidence/faults.json').read_bytes())
    return {k:reproduce(record,k,saved[k]) for k in ('history','erased')}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    result = json.dumps(experiment(), indent=2, ensure_ascii=False)+'\n'
    if parser.parse_args().check:
        check(result == (HERE/'evidence/batch.json').read_text(encoding='utf8'))
        print('PASS independent mutation decisions and shortest-prefix checks')
    else:
        print(result, end='')
