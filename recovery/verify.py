"""Check the finite pieces of the single-start recovery bound."""
import subprocess
from pathlib import Path
import certificate
import experiment
import pattern
import reserve
import factor
import pairs
import residues
import saturation

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for arg in ('--version','Recovery.lean','Factor.lean','Pair.lean','Saturation.lean'):
        out=subprocess.check_output(['lean',arg],cwd=Path(__file__).parent,encoding='utf8')
        if 'warning:' in out or 'sorryAx' in out:raise RuntimeError(out)
        print(out,end='')
    certificate.verify()
    experiment.verify()
    pattern.witness()
    reserve.verify()
    factor.verify()
    pairs.verify()
    residues.verify()
    saturation.verify()
