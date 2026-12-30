"""A two-publication test and a six-bit counterexample to unproved repetition."""
from copy import deepcopy
from pathlib import Path
import argparse, json
from design import EVENTS, ROOT, LAB, oracle, follow, explore, require, walk

HERE = Path(__file__).resolve().parent
CYCLE = LAB/'循环接口'


def boundary_mutant(machine):
    """Keep the inputs and the six-bit budget. Create five distinct copied rows."""
    m = deepcopy(machine)
    rows = m['table']
    seq = EVENTS[:4]
    clones = [walk(m, seq[:j])[1] for j in range(5)]
    offset = len(rows)
    for j,row in enumerate(clones):
        copy = deepcopy(rows[row])
        copy['code'] = ['duplicate', row]
        rows.append(copy)
    # Last return d1, after all other returns and with no new T yet.
    cut, s = walk(machine, EVENTS[:-1])
    require(cut == (0,128) and follow(machine,s,'d1') == machine['start'], 'trigger')
    rows[s]['next'][EVENTS.index('d1')] = offset
    for j,a in enumerate(seq):
        rows[offset+j]['next'][EVENTS.index(a)] = offset+j+1
    # A correct post output, then an incorrect update on the next legal return.
    rows[offset+4]['next'][EVENTS.index('a0')] = machine['start']
    require(len(rows) == 57 and (len(rows)-1).bit_length()==6, 'same width')
    return m


def finite(machine, names):
    g = json.loads((CYCLE/'triangle.ges.json').read_bytes())
    w = json.loads((HERE/'evidence/triangle.readiness.json').read_bytes())
    label = {e['id']:names[e['action']] for e in g['ebes']['events']}
    names_at = [label[k] for k in w['order']]
    todo = [(0,ROOT,machine['start'])]
    seen = set(todo)
    source_edges = set()
    checked = 0
    pairs = set()
    terminal = set()
    for mask,x,i in todo:
        out, moves = oracle(x)
        require(out == machine['table'][i]['out'], 'wrong output in finite observation')
        row = w['rows'][str(mask)]
        if not row['active']:
            require(mask == 65535 and x == (0,255), 'finite horizon')
            terminal.add((x,i))
            continue
        pairs.add((x,i))
        actions = {names_at[j]:j for j in row['ready']}
        require(len(actions) == len(row['ready']) and actions.keys() == moves.keys(), 'fold')
        for a,j in actions.items():
            next_mask, active = row['moves'][str(j)]
            require(active == w['rows'][str(next_mask)]['active'], 'mask')
            source_edges.add((mask,j))
            checked += 1
            node = (next_mask,moves[a],follow(machine,i,a))
            if node not in seen:
                seen.add(node)
                todo.append(node)
    require(len({m for m,_,_ in seen})==281 and len(source_edges)==1071, 'coverage')
    # Terminal nodes may be folded only with a justified continuation.
    closed = set()
    for x,i in pairs:
        for a,t in oracle(x)[1].items():
            e = (t,follow(machine,i,a))
            if e not in pairs:
                closed.add(e)
    require(closed == terminal-pairs, 'boundary comparison')
    return dict(table_rows=len(machine['table']), bits=(len(machine['table'])-1).bit_length(),
                configurations=281, source_edges=1071, reached_nodes=len(seen),
                checked_steps=checked, nonterminal_pairs=len(pairs),
                post_codes=sorted(i for _,i in terminal),
                missing_for_induction=sorted(i for _,i in closed))


def experiment():
    data = json.loads((CYCLE/'verified.json').read_bytes())
    fold = data['extended']['source']['fold']
    names = dict(zip(fold['action_keys'],fold['labels']))
    examples = data['smoke']['examples']
    h,e = [examples[k]['test']['machine'] for k in ('history','erased')]
    m = boundary_mutant(e)
    result = {k:finite(f,names) for k,f in [('history',h),('erased',e),('mutant',m)]}
    for k,f in [('history',h),('erased',e)]:
        require(not result[k]['missing_for_induction'] and
                result[k]['nonterminal_pairs']==explore(f)['stats']['pairs'], 'closure '+k)
    failure = explore(m)
    path = failure['counterexample']
    require(result['mutant']['missing_for_induction']==[56] and len(path)==17, 'late failure')
    require(path[-1]=='a0' and walk(m,path[:-1])==((0,255),56), 'post horizon')
    for k in range(len(path)):
        x,i = walk(m,path[:k])
        require(m['table'][i]['out']==oracle(x)[0], 'earlier error')
    result['first_cyclic_failure'] = failure
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--check', action='store_true')
    output = json.dumps(experiment(),ensure_ascii=False,indent=2)+'\n'
    if cli.parse_args().check:
        require(output == (HERE/'evidence/horizon.json').read_text(encoding='utf8'), 'horizon result')
        print('PASS finite observations, two inductive folds and one shortest 17-action failure')
    else:
        print(output,end='')
