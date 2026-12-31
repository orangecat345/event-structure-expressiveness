"""Run 09 uses the same signed input packing, driver, gate, corners,
and raw-log parser as run 08. Only planned.mem and sealed.json change.
All path substitutions are scoped to this Python process, never saved to 08.
"""
import sys,json,lzma,argparse
from types import SimpleNamespace
from contextlib import contextmanager,ExitStack
from unittest.mock import patch
import frontier as F
from frontier import E,BASE,B,need,R
import vm, future as L
FOLDER=BASE/'local'/'admission_r9'
META=E/'captured.json'
DATA=E/'captured.jsonl.xz'
REPORT=E/'score.json'
def frozen():
    h=F.run()
    need(h['sealed']=='3bb7d6c19783fce9eee36eef0bbebb0e51888fbbf937b9816736c846cc184cee')
    return h['sealed'],h['predicted'],json.loads(F.SEAL.read_bytes())['counts']
def plan():
    b=list(map(B.decode,F.MEM.read_text('ascii').splitlines()))
    need(b==F.vectors())
    return b
@contextmanager
def ninth():
    original=vm.inputs
    def inputs(kind):
        need(kind=='blind')
        guest,unchanged,send=original(kind)
        need(send.pop('sent.sha256')==vm.manifest(send))
        send.update({'planned.mem':F.MEM.read_bytes(),'sealed.json':F.SEAL.read_bytes()})
        send['sent.sha256']=vm.manifest(send)
        return guest,unchanged,send
    cfg=SimpleNamespace(run=frozen,planned=plan,VECTORS=F.MEM,COMMIT=F.SEAL,EXPECTED=F.FCAST)
    with ExitStack()as stack:
        stack.enter_context(patch.object(vm,'inputs',inputs))
        for k,v in dict(FOLDER=FOLDER,META=META,DATA=DATA,B=cfg).items():
            stack.enter_context(patch.object(L,k,v))
        yield
def source(write=False):
    with ninth():return L.source(write)
def cases():
    with ninth():yield from L.cases()
def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument('action',choices=['inputs','new','fetch','status','note','parse','verify'])
    op=pa.parse_args().action
    frozen()
    if op=='parse' or op=='verify':
        if op=='parse':need(not META.exists() and not DATA.exists())
        print(source(op=='parse')['decoded_sha256'])
        return
    with ninth():
        if op=='inputs':
            _,z,t=vm.inputs('blind')
            print(len(z),len(t),R.digest(t['sealed.json']))
        elif op=='new':
            vm.fresh('blind',FOLDER)
            vm.fetch(FOLDER)
        elif op=='fetch':vm.fetch(FOLDER)
        elif op=='status':vm.ssh('builtin cd '+vm.remote(FOLDER)+' && tail -12 progress.txt',stream=True)
        elif op=='note':vm.note(FOLDER,BASE/'09_admission.md')
if __name__=='__main__':main()
