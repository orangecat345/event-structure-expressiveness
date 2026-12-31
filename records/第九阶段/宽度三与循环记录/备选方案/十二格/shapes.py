from pathlib import Path
import sys,subprocess,tempfile
H=Path(__file__).resolve().parent
E=H/'evidence'
P=H.parent/'七十六'
sys.path.insert(0,str(P))
import survey,scores
from survey import need
def inputs():
    data=scores.rooted()+scores.load(P/'evidence'/'minimal38.txt')
    shapes=set()
    for m in data:
        for i in range(0,16,4):
            shapes.add((m.bit_count(),*sorted((m&x).bit_count()for x in scores.MASKS[i:i+4])))
    return ''.join(' '.join(map(str,t))+'\n'for t in sorted(shapes)).encode()
def run(n=84):
    survey.H=H
    with tempfile.TemporaryDirectory()as tmp:
        exe=survey.compile_cpp('grid',tmp)
        a=subprocess.run([str(exe),str(n)],input=inputs(),capture_output=True,timeout=360)
        need(not a.returncode,a.stderr[-200:])
        return a.stdout.replace(b'\r\n',b'\n')
if __name__=='__main__':
    print(inputs().decode())
    for line in run(85).splitlines():
        if line.startswith(b'S'):print(line)
