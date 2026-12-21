"""Fast check of the witnesses. Use families.py to recompute optimality."""
import json
import subprocess
import sys
from pathlib import Path
from families import PATH,points
from controllers import barrier,paired,two_banks,verify


def run(*args):
    out=subprocess.check_output(args,cwd=Path(__file__).parent,encoding='utf8')
    if 'warning:' in out or 'sorryAx' in out:raise RuntimeError(out)
    print(out,end='',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    run('lean','--version')
    run('lean','Construction.lean')
    for n in range(1,11):
        assert barrier(n,False)==(n+1,2*n+2,(n+3)//2)
        assert barrier(n,True)==(n+2,n+2,1)
    print('WaitMerge/NatSplit 1..10')
    for kind in ('fifo','route'):
        for n in range(1,7):
            assert verify(paired(n,kind))[:3]==(2*n+1,3,1)
        for a,b in ((2,2),(4,2),(4,4),(2,8),(8,8)):
            result=verify(two_banks(a,b,kind))
            assert result[:3]==(a+b+1,3,1)
            print(kind,a,b,result)
    costs=points(json.loads(PATH.read_bytes()))
    for name,value in costs.items():print(name,value)
    print('Checked',sum(map(len,costs.values())),'controllers on',len(costs),'fronts')
    run(sys.executable,'-B','models.py')
    run(sys.executable,'-B','processes.py')
    run(sys.executable,'-B','permissions.py')
