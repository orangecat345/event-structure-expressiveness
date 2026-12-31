"""The synchronous witness Z, two independent grid checks and all mixed upper bounds."""
from collections import Counter
from pathlib import Path
import tempfile

from verify import run
import axes
import witness


def grids():
    spec=axes.Z
    one=list(axes.tables(spec))
    m=Counter(len(set(t)) for t in one)
    low=Counter(len(mask) for t,mask in axes.survivors(spec))
    assert len(one)==len(set(one))==70 and min(m)==4 and min(low)==6
    rows=[(i,m[i],low[i]) for i in range(3,9)]
    print('rank, tables, no persistent quadruple',rows)
    data=axes.data(spec)
    assert int(data.split()[0])==7
    witness.upper(True)
    jobs=[(47-2*b,b) for b in range(15,8,-1)]
    with tempfile.TemporaryDirectory() as d:
        for name in ('grids','second'):
            exe=str(Path(d)/(name+'.exe'))
            run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17',
                 '-DSYNCHRONOUS_Z',name+'.cpp','-o',exe])
            stdin=data if name=='grids' else ''
            log=run([exe,'36','9'],4,stdin)
            witness.verify_candidate(log,name=='second',spec)
            print(name,'control checked independently: 36 codes, persistent clique 9',flush=True)
            if name=='grids':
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
                if not line.startswith(f'DONE cap={k} clique<={b} cases=28 nodes='):
                    raise RuntimeError(line)
                print(name,line,flush=True)
    print('two Z copies, code count + twice the persistent clique >= 48')
    print('strict mixed products up to four factors: 3^p 4^q')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for arg in ['--version','Mixed.lean']:
        log=run(['lean',arg])
        if 'sorryAx' in log or 'warning:' in log:raise RuntimeError(log)
        print(log,end='')
    grids()
