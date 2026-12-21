"""Fast verification for the masking bounds."""
from pathlib import Path
import subprocess
from audit import audit
from bounds import certificates

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for arg in ('--version','Stability.lean'):
        out=subprocess.check_output(['lean',arg],cwd=Path(__file__).parent,encoding='utf8')
        if 'warning:' in out or 'sorryAx' in out:raise RuntimeError(out)
        print(out,end='')
    certificates()
    audit()
