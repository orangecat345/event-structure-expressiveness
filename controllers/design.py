"""A finite, independent design check on the two archived cyclic controllers.

The oracle uses only registrations and outstanding named returns. It never
calls the synthesizer. A disabled input imposes no obligation on a controller.
"""
from collections import defaultdict, deque
from pathlib import Path
import argparse
import json

LAB = Path(__file__).resolve().parent/'第九阶段'/'事件结构谱分类'/'合成算术上同调'
EVENTS = 'T1 T2 T3 F a0 a1 b0 b1 c0 c1 d0 d1'.split()
SUPPORT = [3, 3, 5, 5, 6, 6, 7, 7]  # T1,T2,T3 have masks 1,2,4.
ROOT = (0, 0)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def oracle(cut):
    """Return the three-bit T mask, F permission, and legal moves."""
    x, y = cut
    blocked = 0
    moves = {}
    for i, wait in enumerate(SUPPORT):
        if y >> i & 1:
            blocked |= wait
            moves[EVENTS[i+4]] = (x, y ^ (1 << i))
    enabled = 7 & ~(blocked | x)
    for i in range(3):
        if enabled >> i & 1:
            moves[EVENTS[i]] = (x | (1 << i), y)
    publish = x == 7 and y == 0
    if publish:
        moves['F'] = (0, 255)
    return [enabled, int(publish), 0, 0], moves


def follow(machine, code, event):
    nxt = machine['table'][code]['next'][EVENTS.index(event)]
    require(type(nxt) is int and 0 <= nxt < len(machine['table']), 'undefined move')
    return nxt


def explore(machine, collapse=None):
    require(machine['actions'] == EVENTS, 'alphabet')
    initial = (ROOT, machine['start'])
    paths = {initial: []}
    pending = deque([initial])
    by_code = defaultdict(list)
    by_cut = defaultdict(list)
    edges = 0
    while pending:
        cut, code = pair = pending.popleft()
        out, moves = oracle(cut)
        if machine['table'][code]['out'] != out:
            return dict(counterexample=paths[pair], cut=cut, expected=out,
                        actual=machine['table'][code]['out'])
        by_code[code].append(cut)
        by_cut[cut].append(code)
        for a, target in moves.items():
            edges += 1
            dest = follow(machine, code, a)
            if collapse and dest == collapse[0]:
                dest = collapse[1]
            node = (target, dest)
            if node not in paths:
                paths[node] = paths[pair] + [a]
                pending.append(node)
    stats = dict(codes=len(by_code), bits=(len(by_code)-1).bit_length(), cuts=len(by_cut),
                 pairs=len(paths), moves=edges, splits=sum(len(t)>1 for t in by_cut.values()),
                 width=max(map(len, by_cut.values())))
    require(len(by_code) == len(machine['table']), 'unused code')
    return dict(stats=stats, paths=paths, by_code=by_code)


def walk(machine, path):
    cut = ROOT
    code = machine['start']
    for a in path:
        cut = oracle(cut)[1][a]
        code = follow(machine, code, a)
    return cut, code


def distinguish(p, q):
    """A shortest common legal suffix producing different permissions, if any."""
    queue = deque([(p, q, [])])
    seen = {(p, q)}
    while queue:
        c, d, word = queue.popleft()
        a, e = oracle(c)
        b, f = oracle(d)
        if a != b:
            return word, [a, b]
        for event in sorted(e.keys() & f.keys()):
            dest = (e[event], f[event])
            if dest not in seen:
                seen.add(dest)
                queue.append((*dest, word+[event]))
    return None


def separation(machine, data, i, j):
    choices = []
    for c in data['by_code'][i]:
        for d in data['by_code'][j]:
            if c == d:
                continue
            ans = distinguish(c, d)
            if ans is None:
                continue
            word, outs = ans
            h, k = data['paths'][c, i], data['paths'][d, j]
            choices.append((len(word), len(h)+len(k), word, h, k, c, d, outs))
    require(choices, 'no pair of contexts separates these rows')
    _, _, word, h, k, c, d, outs = min(choices)
    require(walk(machine, h) == (c, i) and walk(machine, k) == (d, j), 'bad contexts')
    for prefix, want in zip([h,k], outs):
        cut, code = walk(machine, prefix + word)
        require(oracle(cut)[0] == machine['table'][code]['out'] == want, 'bad suffix')
    return dict(codes=[i,j], contexts=[h,k], cuts=[c,d], common_suffix=word, outputs=outs)


def obligations(machine, data):
    """Keep exactly the code-level edges used by some legal prefix."""
    used = {i:{} for i in data['by_code']}
    for (cut, i), prefix in data['paths'].items():
        for a, target in oracle(cut)[1].items():
            j = follow(machine, i, a)
            require((target,j) in data['paths'], 'closure')
            used[i].setdefault(a, (j, prefix))
    return used


def conflict(machine, used, i, j):
    # The two prefixes witnessing an edge may change at EACH implication.
    # A chain is not necessarily a single legal word in the physical system.
    pending = deque([(i, j, [])])
    seen = {(i,j)}
    while pending:
        x, y, chain = pending.popleft()
        if machine['table'][x]['out'] != machine['table'][y]['out']:
            return chain
        for event in sorted(used[x].keys() & used[y].keys()):
            p, h = used[x][event]
            q, k = used[y][event]
            if (p,q) in seen:
                continue
            step = dict(rows=[x,y], contexts=[h,k], event=event, targets=[p,q])
            pending.append((p,q,chain+[step]))
            seen.add((p,q))
    return None


def verify_chain(machine, i, j, chain):
    require(chain is not None, 'no forced distinction')
    pair = [i, j]
    for step in chain:
        require(step['rows'] == pair, 'broken implication')
        a = step['event']
        for h, x, y in zip(step['contexts'], pair, step['targets']):
            require(walk(machine, h)[1] == x and walk(machine, h+[a])[1] == y, 'bad real edge')
        pair = step['targets']
    outs = [machine['table'][v]['out'] for v in pair]
    require(outs[0] != outs[1], 'no output contradiction')
    return outs


def quotient_audit(machine, data):
    from itertools import combinations
    from collections import Counter
    used = obligations(machine, data)
    direct, implied = Counter(), Counter()
    exceptional = []
    for i, j in combinations(sorted(used), 2):
        chain = conflict(machine, used, i, j)
        outputs = verify_chain(machine, i, j, chain)
        implied[len(chain)] += 1
        # Compare with the stronger demand that both complete suffixes be
        # legal from two fixed physical cuts. Search until a fixed point.
        length = min((len(w[0]) for c in data['by_code'][i] for d in data['by_code'][j]
                      if (w := distinguish(c,d)) is not None), default=None)
        if length is None:
            exceptional.append(dict(pair=[i,j], implications=chain, final_outputs=outputs))
        else:
            require(len(chain) <= length, 'common suffix should induce an implication chain')
            direct[length] += 1
    def bins(h):
        return {str(k):h[k] for k in sorted(h)}
    return dict(pairs=sum(implied.values()), legal_suffix_by_length=bins(direct),
                forced_by_depth=bins(implied), needs_new_context=exceptional)


def experiment():
    record = json.loads((LAB/'循环接口/verified.json').read_bytes())
    xy = record['smoke']['examples']
    machines = {key: xy[key]['test']['machine'] for key in ('history', 'erased')}
    observed = {k: explore(m) for k,m in machines.items()}
    stats = {k:v['stats'] for k,v in observed.items()}
    require([stats[k]['codes'] for k in machines] == [50,52], 'stored codes')
    require([stats[k]['width'] for k in machines] == [2,1], 'width')
    require(all(d['cuts'] == 272 for d in stats.values()), 'cuts')
    sample = record['extended']['source']['history']['square']
    p, q = [sample['prefix']+sample[k] for k in ('order','other')]
    runs = {k: [walk(m,p),walk(m,q)] for k,m in machines.items()}
    cuts = {c for row in runs.values() for c,_ in row}
    require(len(cuts) == 1, 'not one cut')
    cut = cuts.pop()
    codes = {k:[s for _,s in row] for k,row in runs.items()}
    i, j = codes['history']
    require(i != j and len(set(codes['erased'])) == 1, 'wrong comparison')
    machine = machines['history']
    witness = separation(machine, observed['history'], i, j)
    bad = [explore(machine, c) for c in ((i,j),(j,i))]
    require(all('counterexample' in b for b in bad), 'missed faulty merger')
    audits = {k:quotient_audit(m, observed[k]) for k,m in machines.items()}
    require([v['pairs'] for v in audits.values()] == [1225,1326], 'row pairs')
    require([len(v['needs_new_context']) for v in audits.values()] == [0,3], 'exceptions')
    return dict(stats=stats, square=dict(paths=[p,q], cut=cut, permission=oracle(cut)[0], codes=codes),
                row_separation=witness, forced_redirections=bad, row_quotients=audits)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare to the stored report')
    result = json.dumps(experiment(), indent=2, ensure_ascii=False)+'\n'
    if parser.parse_args().check:
        expected = (Path(__file__).resolve().parent/'evidence/design.json').read_text(encoding='utf8')
        require(result == expected, 'design report mismatch')
        print('PASS design: independent oracle, two closures, one square, two contexts, two mutations, 2551 row pairs')
    else:
        print(result, end='')
