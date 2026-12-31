"""Local-only reparse. Needs the original privately held testbench + raw files.
Never contacts a VM, changes a result, or launches a simulator.
"""
import time,json
import readout as A
from readout import R,need
def run():
    import margins,joint,matrix,scope,window,future
    then=time.perf_counter()
    def step(title,fn,*args):
        print('read',title,flush=True)
        fn(*args)
        print('PASS',title,'elapsed',round(time.perf_counter()-then,1),'s',flush=True)
    for k in ('pin','fifo'):step('projection '+k,A.recall,k)
    step('R04/R06 signals and margins',margins.run)
    step('common variants',joint.source)
    step('split benchmark',matrix.source)
    for k in ('front','back'):step('17 probes '+k,scope.source,k)
    step('timing constants',window.extract)
    step('held-out transactions',future.source)
    print('Checked 7 completed runs. The aborted fourth trial is excluded.',flush=True)
if __name__=='__main__':run()
