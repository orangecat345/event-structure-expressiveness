"""Reproduce all reported results with Python 3.10+ and Lean 4.34.1."""
from pathlib import Path
import shutil
import tempfile
import subprocess
import sys
root=Path(__file__).resolve().parent
lean=shutil.which('lean')
if lean is None: raise RuntimeError('Add Lean 4.34.1 to PATH before running this script.')
if not __debug__: raise RuntimeError('Run Python with assertions enabled.')
def execute(args):
    out=subprocess.check_output(args,cwd=root,encoding='utf-8')
    if 'sorryAx' in out or 'warning:' in out:raise RuntimeError(out)
    print(out,end='',flush=True)

if __name__=='__main__':
    execute([lean,'--version'])
    for source in ('Record.lean','Growth.lean','Lift.lean','Amplify.lean','Sensors.lean','Profile.lean','BranchCost.lean'):
        execute([lean,source])
    expected=[[9,225,9],[10,1283,9],[11,10556,8],[12,84887,6]]
    with tempfile.TemporaryDirectory() as temp:
        for source in ('face.cpp','recheck.cpp'):
            exe=str(Path(temp)/(source+'.exe'))
            subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',source,'-o',exe],
                           cwd=root,check=True)
            output=subprocess.check_output([exe],text=True,cwd=root)
            rows=[list(map(int,line.split())) for line in output.splitlines()]
            if rows!=expected or any(e+w<18 for e,_,w in rows):
                raise ValueError((source,rows))
            print(source,rows,flush=True)
            subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-DPROFILE14',
                            source,'-o',exe],cwd=root,check=True)
            report=subprocess.check_output([exe],text=True,cwd=root).strip()
            if report.split()[:-1]!=['profile','verified','13','6','14','5','nodes'] or int(report.split()[-1])<=0:
                raise ValueError((source,report))
            print(source,report,flush=True)
        exe=str(Path(temp)/'width.exe')
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','width.cpp','-o',exe],
                       cwd=root,check=True)
        for n,k,w in ((2,5,3),(3,11,7),(3,14,3)):
            output=subprocess.check_output([exe,str(n),str(k),str(w),'30000000'],text=True,cwd=root)
            if [int(a) for a in output.split()[:4]]!=[n,k,w,0]:
                raise ValueError(output)
            print('C++ width exclusion (n,k,w,feasible,nodes)',output.strip(),flush=True)
    print('A3 lower bound',min(e+9+w for e,_,w in expected),'upper bound',3**3)
    execute([sys.executable,'-B','profile_bounds.py'])
    for f in ('audit.py','census.py','examples.py','rigidity.py','obstruction.py','width.py','sensors.py','branches.py'):
        print(f,flush=True)
        execute([sys.executable,'-B',f])
