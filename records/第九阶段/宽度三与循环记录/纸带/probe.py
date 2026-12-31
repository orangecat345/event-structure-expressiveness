from pathlib import Path
import sys, tempfile
HERE=Path(__file__).resolve().parent
sys.path.insert(1,str(HERE.parent))
from incidence import Study,require
from controller import Machine,build,compile_cpp,compare
from corner import execute
import json
PUB=(8,9,10,11)
A=PUB+(1,6,7,3)
B=PUB+(1,4,5,3)+(0,2,6,7)+PUB+(1,3,5,4)
def example(m,tapes):
    s=Study(tapes,m.start,m.step)
    refs=[[execute((0,0),t[:i])for i in range(len(t)+1)]for t in tapes]
    for z,c in s.graph:compare(m,[r[i]for r,i in zip(refs,z)],c)
    return s
def demo(tmp,w,exe):
    path=Path(tmp)/f'{w}.bin'
    build(path,width=w,exe=exe)
    m=Machine(path)
    s=example(m,((),A,A)if w==3 else(B,B,B))
    if __name__=='__main__':print(w,json.dumps(s.summary()),flush=True)
    if w==3 and __name__=='__main__':print(s.summary(True)['witnesses'][:1])
    return s
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as tmp:
        exe=compile_cpp('replay.cpp',tmp)
        for w in [3,5,4,6,7,2,8]:demo(tmp,w,exe)
