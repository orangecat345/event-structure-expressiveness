"""Run both quotient searches, positive instances, Lean and the full upper bounds."""
from collections import Counter
from pathlib import Path
import subprocess
import tempfile
import argparse

import axes
import witness
import bounds
ROOT=Path(__file__).resolve().parent


def run(cmd,expected=0,stdin='',timeout=900):
    r=subprocess.run(cmd,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                     encoding='utf8',input=stdin,timeout=timeout)
    if r.returncode!=expected or r.stderr.strip():
        raise RuntimeError((cmd,r.returncode,r.stdout,r.stderr))
    return r.stdout


def main(extra=False):
    if not __debug__:raise RuntimeError('Enable assertions')
    for arg in ['--version','Lift.lean']:
        log=run(['lean',arg])
        if 'sorryAx' in log or 'warning:' in log:raise RuntimeError(log)
        print(log,end='')
    w=list(axes.tables())
    m=Counter(len(set(t)) for t in w)
    low=Counter(len(set(t)) for t,b in axes.survivors())
    assert len(w)==len(set(w))==408 and min(m)==3 and min(low)==5
    rows=[(i,m[i],low[i]) for i in range(3,9)]
    print('rank, tables, no persistent triple',rows)
    data=axes.data()
    assert int(data.split()[0])==38
    witness.upper()
    with tempfile.TemporaryDirectory() as d:
        for name in ('grids','second'):
            exe=str(Path(d)/(name+'.exe'))
            run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',name+'.cpp','-o',exe])
            stdin=data if name=='grids' else ''
            log=run([exe,'14','8'],4,stdin)
            witness.verify_candidate(log,name=='second')
            print(name,'control checked independently: 14 codes, persistent clique 8',flush=True)
            jobs=[(26-2*b,b) for b in range(8,3,-1)]
            if extra:jobs.extend([(13,8),(15,7),(16,6),(18,5),(20,4)])
            if name=='grids' or extra:
                records=[]
                for k,b in jobs:
                    text=run([exe,str(k),str(b)],stdin=stdin)
                    records.append(next(line for line in text.splitlines() if line.startswith('DONE ')))
            else:
                text=run([exe])
                assert text.splitlines()[0]=='single axis '+' '.join(f'{u}/{v}' for _,u,v in rows)
                records=text.splitlines()[1:]
            assert len(records)==len(jobs)
            for (k,b),line in zip(jobs,records):
                if not line.startswith(f'DONE cap={k} clique<={b} cases=741 nodes='):
                    raise RuntimeError(line)
                # Search order and compiler details may change node totals.
                print(name,line,flush=True)
    print('reduced two-copy count + twice the persistent clique >= 27')
    print('strict four-copy bounds',81,81)
    bounds.check()
    if extra:bounds.check(True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--extra',action='store_true')
    main(p.parse_args().extra)
