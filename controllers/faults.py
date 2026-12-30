"""Mutation audit for two fixed tables and one explicit, unsound pruning rule.

Every replacement changes one used successor to one other existing code.
All trials start from reset. The weak rule still checks the visible output
on EVERY examined edge, even if the target cut was already visited.
"""
from collections import Counter
from copy import deepcopy
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
from design import LAB, EVENTS, ROOT, oracle, explore, require, walk


def world():
    keys = [ROOT]
    numbers = {ROOT:0}
    permissions, edges = [], []
    for cut in keys:
        expected, moves = oracle(cut)
        permissions.append(expected)
        entries = []
        for a in EVENTS:
            if a not in moves:
                continue
            d = moves[a]
            if d not in numbers:
                numbers[d] = len(keys)
                keys.append(d)
            entries.append((EVENTS.index(a), numbers[d]))
        edges.append(entries)
    require(len(keys) == 272 and sum(map(len,edges)) == 1058, 'world')
    return permissions, edges


def run(start, trans, outputs, permissions, edges, paired):
    # (cut, code) vs only cut as visited key. The same queues and I/O tests
    # are used on the two sides. Enumerate reachable pairs to a fixed point.
    jobs = [(0, start)]
    n = len(trans)
    seen = bytearray(len(edges) * (n if paired else 1))
    seen[start if paired else 0] = 1
    if outputs[start] != permissions[0]:
        return 'output'
    for x, s in jobs:
        row = trans[s]
        for ev, y in edges[x]:
            t = row[ev]
            if t is None:
                return 'undefined'
            if outputs[t] != permissions[y]:
                return 'output'
            key = y*n+t if paired else y
            if not seen[key]:
                seen[key] = 1
                jobs.append((y,t))
    return 'pass'


def audit(m):
    base = explore(m)
    outputs = [r['out'] for r in m['table']]
    trans = [list(r['next']) for r in m['table']]
    start = m['start']
    expected, edges = world()
    reverse = [list(reversed(r)) for r in edges]
    touched = sorted({(s,EVENTS.index(a)) for cut,s in base['paths'] for a in oracle(cut)[1]})
    counts = Counter(trials=0, paired_pass=0, paired_output=0, paired_undefined=0, missed_by_both=0)
    equivalent = []
    locations = {'ascending': Counter(), 'descending': Counter()}
    trace = hashlib.sha256()
    decisions = hashlib.sha256()
    for (s, a), new in product(touched, range(len(trans))):
        old = trans[s][a]
        if old == new:
            continue
        trans[s][a] = new
        truth = run(start, trans, outputs, expected, edges, True)
        if truth == 'pass':
            candidate = deepcopy(m)
            candidate['table'][s]['next'][a] = new
            independent = explore(candidate)
            equivalent.append(dict(change=[s,EVENTS[a],old,new], stats=independent['stats']))
        kept = []
        for tag, order in [('ascending', edges), ('descending', reverse)]:
            result = run(start, trans, outputs, expected, order, False)
            require(truth != 'pass' or result == 'pass', 'false alarm')
            if truth != 'pass' and result == 'pass':
                locations[tag][str(s)+'/'+EVENTS[a]] += 1
                kept.append(tag)
        counts['trials'] += 1
        counts['paired_'+truth] += 1
        counts['missed_by_both'] += int(len(kept) == 2)
        decisions.update(bytes([s,a,new,int(truth=='pass'),int('ascending' in kept),int('descending' in kept)]))
        trace.update(json.dumps([s,a,new,truth,kept],separators=(',',':')).encode('ascii') + b'\n')
        trans[s][a] = old
    require(counts['trials'] == len(touched)*(len(trans)-1), 'coverage')
    return dict(used_entries=len(touched), counts=dict(counts), equivalent=equivalent, decisions=decisions.hexdigest(), sha256=trace.hexdigest(),
                missed={k:sum(t.values()) for k,t in locations.items()},
                missed_by_entry={k:dict(t) for k,t in locations.items()})


def example(m):
    changed = deepcopy(m)
    row = changed['table'][16]['next']
    a = EVENTS.index('c0')
    require(row[a] == 9, 'source entry')
    row[a] = 10
    # Independently reconstruct the exact outgoing checks of the weak traversal.
    queue = [(ROOT, changed['start'])]
    seen = {ROOT}
    used = set()
    inspected = 0
    for cut, s in queue:
        out, moves = oracle(cut)
        require(changed['table'][s]['out'] == out, 'source output')
        for ev in EVENTS:
            if ev not in moves:
                continue
            d = moves[ev]
            v = changed['table'][s]['next'][EVENTS.index(ev)]
            used.add((s,ev))
            inspected += 1
            require(v is not None and changed['table'][v]['out'] == oracle(d)[0], 'edge output')
            if d not in seen:
                queue.append((d,v))
                seen.add(d)
    require((16,'c0') not in used and len(seen)==272 and inspected==1058, 'weak run')
    bad = explore(changed)
    path = bad['counterexample']
    require(walk(changed, path[:-2])[1] == 16 and path[-2:] == ['c0','d1'], 'witness')
    require(walk(changed, path[:-1])[1] == 10 and walk(m, path[:-1])[1] == 9, 'redirection')
    require(changed['table'][10]['out'] == m['table'][9]['out'], 'not delayed')
    for k in range(len(path)):
        x, t = walk(changed, path[:k])
        require(oracle(x)[0] == changed['table'][t]['out'], 'premature discrepancy')
    require(bad['expected'] == [2,0,0,0] and bad['actual'] == [0,0,0,0], 'T2')
    return dict(changed=[16,'c0',9,10], cuts=len(seen), checked_edges=inspected,
                distinct_entries=len(used), paired_failure=bad)


def experiment():
    record = json.loads((LAB/'循环接口/verified.json').read_bytes())
    cases = record['smoke']['examples']
    h, e = [cases[k]['test']['machine'] for k in ('history','erased')]
    return dict(example=example(h), history=audit(h), erased=audit(e))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    result = json.dumps(experiment(), indent=2, ensure_ascii=False)+'\n'
    if parser.parse_args().check:
        expected = (Path(__file__).resolve().parent/'evidence/faults.json').read_text(encoding='utf8')
        require(result == expected, 'mutation report mismatch')
        print('PASS mutations: both machines, all used entries, two fixed traversal orders')
    else:
        print(result, end='')
