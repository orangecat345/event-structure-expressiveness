"""Check an arbitrary deterministic table against the fixed, named cyclic interface.

Input format matches the two archived machines. A row output is
[T-permission mask, F-permission, 0, 0]. Disabled actions are unconstrained.
"""
from collections import defaultdict
from pathlib import Path
import argparse, json
from design import LAB, EVENTS, ROOT, oracle, require


def validate(m):
    require(isinstance(m,dict) and m['actions']==EVENTS, 'input alphabet or order')
    rows = m['table']
    require(isinstance(rows,list) and type(m['start']) is int and 0<=m['start']<len(rows), 'reset')
    for i,r in enumerate(rows):
        value, updates = r['out'], r['next']
        require(isinstance(value,list) and len(value)==4 and all(type(x) is int for x in value)
                and value[2:]==[0,0] and 0<=value[0]<8 and 0<=value[1]<2, 'output row '+str(i))
        require(isinstance(updates,list) and len(updates)==12 and
                all(j is None or type(j) is int and 0<=j<len(rows) for j in updates),
                'successor row '+str(i))


def certificate(m, relation):
    """Check closure directly, then reject an extraneous (unreachable) pair."""
    validate(m)
    r = {((x,y),i) for x,y,i in relation}
    require(len(r)==len(relation), 'duplicate entries')
    initial = ROOT,m['start']
    require(initial in r,'missing reset')
    stack = [initial]
    seen = {initial}
    by_cut = defaultdict(set)
    while stack:
        c,i = p = stack.pop()
        by_cut[c].add(i)
        out, moves = oracle(c)
        row = m['table'][i]
        require(row['out']==out,'output mismatch at '+str(p))
        for a,d in moves.items():
            t = row['next'][EVENTS.index(a)]
            require(t is not None and (d,t) in r,'missing successor at '+str((p,a)))
            if (d,t) not in seen:
                seen.add((d,t))
                stack.append((d,t))
    require(r==seen,'non-minimal relation')
    return max(map(len,by_cut.values()))


def audit(m, cap=None, dump=False):
    validate(m)
    require(cap is None or cap>0, 'max-pairs must be positive')
    initial = ROOT,m['start']
    todo = [initial]
    link = {initial:None}
    at = defaultdict(list)
    def path(z):
        word = []
        while link[z] is not None:
            z,a = link[z]
            word.append(a)
        return word[::-1]
    for c,i in todo:
        pair = c,i
        at[c].append(i)
        expect, moves = oracle(c)
        row = m['table'][i]
        if row['out']!=expect:
            return dict(status='FAIL',reason='wrong output',path=path(pair),
                        cut=c,code=i,expected=expect,actual=row['out'])
        for a,d in moves.items():
            t = row['next'][EVENTS.index(a)]
            if t is None:
                return dict(status='FAIL',reason='undefined legal update',path=path(pair)+[a],
                            cut_before=c,code_before=i)
            dest = d,t
            if dest in link:
                continue
            if cap is not None and len(todo)>=cap:
                return dict(status='UNKNOWN',reason='pair limit',pairs=len(todo),
                            first_omitted=path(pair)+[a])
            link[dest] = pair,a
            todo.append(dest)
    r = sorted([x,y,s] for (x,y),s in todo)
    width = certificate(m,r)
    codes = len({s for _,s in todo})
    cut = max(at,key=lambda c:len(at[c]))
    result = dict(status='PASS', cuts=len(at), pairs=len(r), codes=codes,
                  bits_if_renumbered=(codes-1).bit_length(), width=width,
                  max_width_cut=cut, witnesses=[dict(code=i,path=path((cut,i))) for i in at[cut]])
    if dump:
        result['certificate'] = r
    return result


def example(key):
    from horizon_test import boundary_mutant
    cases = json.loads((LAB/'循环接口/verified.json').read_bytes())['smoke']['examples']
    if key=='window57':
        return boundary_mutant(cases['erased']['test']['machine'])
    return cases[key]['test']['machine']


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--input',type=Path,help='machine JSON')
    group.add_argument('--case',choices=['history','erased','window57'],default='history')
    cli.add_argument('--max-pairs',type=int)
    cli.add_argument('--max-width',type=int,help='also restrict reachable codes per cut')
    cli.add_argument('--certificate',action='store_true',help='include exact reachable pairs')
    args = cli.parse_args()
    try:
        require(args.max_width is None or args.max_width>=0, 'negative width')
        m = json.loads(args.input.read_bytes()) if args.input else example(args.case)
        result = audit(m,args.max_pairs,args.certificate)
    except (OSError, KeyError, TypeError, ValueError) as e:
        print(json.dumps(dict(status='INVALID', reason=str(e))))
        return 4
    status = {'PASS':0,'FAIL':1,'UNKNOWN':2}[result['status']]
    if not status and args.max_width is not None:
        ok = result['width']<=args.max_width
        result['width_contract'] = dict(limit=args.max_width,satisfied=ok)
        if not ok:
            status = 3
    print(json.dumps(result,indent=2))
    return status


if __name__ == '__main__':
    raise SystemExit(main())
