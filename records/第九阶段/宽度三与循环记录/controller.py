"""Build and operate an optimal three-loop code table.

    python -B controller.py price --masks 1 3 3
    python -B controller.py demo --width 3 --masks 1 3 3
    python -B controller.py build --width 3 --masks 1 3 3 --output work.bin
    python -B controller.py run --file work.bin 0.8 0.9 0.10 0.11 0.0
"""
import argparse
from dataclasses import dataclass
from itertools import product
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
from typing import NamedTuple
from reference import HERE,demand
import observed

def bitmask(value):
    x=int(value,0)
    if not 0<=x<=7:raise argparse.ArgumentTypeError('choose a mask in 0..7')
    return x

def choose(width=3,masks=(0,0,0)):
    demand(type(width) is int and width>=1,'width must be positive')
    w=min(width,8)
    masks=tuple(masks)
    demand(len(masks)==3 and all(type(i)is int and 0<=i<=7 for i in masks),'masks')
    h=tuple(2*j.bit_count() for j in masks)
    scheme='table'
    if w==2:scheme='pair'
    if w==3:scheme=observed.best(h)[1]
    if w==1:scheme='pure'
    if w==8:scheme='product'
    special=max(range(3),key=h.__getitem__) if scheme in ('pair','restricted')else None
    order=tuple(sorted(range(3),key=lambda i:i!=special))
    cost=observed.price(h,w)
    q=HERE/'tables'/f'w{w}.txt'
    if scheme in ('restricted','standard'):q=HERE/'evidence'/'balanced131079.txt'
    return dict(width=w,masks=masks,scheme=scheme,special=special,order=order,
                codes=cost,bits=(cost-1).bit_length(),grid=q.relative_to(HERE).as_posix())

def compile_cpp(source,folder):
    folder=Path(folder).resolve()
    path=folder/(Path(source).stem+('.exe' if os.name=='nt' else ''))
    cmd=[os.getenv('CXX','g++'),'-std=c++17','-O2','-Wall','-Wextra']
    if os.name=='nt':cmd+=['-static']
    subprocess.run(cmd+[str(HERE/source),'-o',str(path)],check=True,cwd=folder)
    return path

def replay(exe,width=3,masks=(0,0,0),output=None,named=False,plan=None):
    if plan is None:plan=choose(width,masks)
    cmd=[str(Path(exe).resolve()),'tables/mode.txt',plan['grid'],'--report',*map(str,plan['masks']),
         '--order',*map(str,plan['order'])]
    if plan['scheme']=='restricted':cmd.append('--thin')
    if named:cmd.append('--named')
    if output:cmd+=['--export',str(Path(output).resolve())]
    p=subprocess.run(cmd,capture_output=True,text=True,cwd=HERE)
    demand(p.returncode==0,'controller failed',p.stderr[-1000:],p.stdout[-1000:],plan)
    r=json.loads(p.stdout)
    demand(r['proposed']==r['codes']==plan['codes'] and r['width']==plan['width'] and
           r['named']==named and r['cuts']==272**3 and r['cuts']==sum(r['histogram'].values())
           and r['pairs']==sum(int(i)*n for i,n in r['histogram'].items()),'unexpected replay',plan,r)
    return r

def build(path,width=3,masks=(0,0,0),named=False,exe=None):
    path=Path(path).resolve()
    if path.exists():raise FileExistsError(f'output already exists: {path}')
    path.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory()as folder:
        f=Path(folder)/'controller.bin'
        plan=choose(width,masks)
        r=replay(exe or compile_cpp('replay.cpp',folder),output=f,named=named,plan=plan)
        probe=Machine(f)
        demand(probe.count==plan['codes'] and probe.masks==plan['masks'],'export header')
        with f.open('rb')as src,path.open('xb')as dest:shutil.copyfileobj(src,dest)
    return dict(plan=plan,replay=r)

class Answer(NamedTuple):
    permit:int
    publish:bool
    reported:int
class Machine:
    """A table lookup is independent of the physical simulator or its history."""
    def __init__(self,path):
        self.data=Path(path).read_bytes()
        fmt=struct.Struct('<4s5I')
        tag,self.count,self.start,*masks=fmt.unpack_from(self.data)
        self.masks=tuple(masks)
        demand(tag==b'GES1' and self.start<self.count and max(masks)<=7 and
               len(self.data)==fmt.size+100*self.count,'not a GES1 table')
    def read(self,code):
        if not 0<=code<self.count:raise IndexError(code)
        z=struct.unpack_from('<I',self.data,24+code*100)[0]
        return tuple(Answer(u&7,bool(u&8),(u>>4)&7)for u in (z>>14,z>>7,z))
    def step(self,code,axis,action):
        """Call only on a promised legal input. Existence is not a legality test."""
        if not (0<=code<self.count and 0<=axis<3 and 0<=action<12):
            raise IndexError((code,axis,action))
        col=8*axis+(action//2 if action<8 else action-4)
        c=struct.unpack_from('<i',self.data,28+100*code+4*col)[0]
        if c<0:raise ValueError('input absent from every source of this code')
        demand(c<self.count,'corrupt table')
        return c

def compare(machine,states,code):
    from corner import out
    expected=tuple(Answer(*out(p),p[0]&j)for p,j in zip(states,machine.masks))
    demand(machine.read(code)==expected,'readout mismatch',states,code,expected,machine.read(code))

def trace(machine,actions):
    """For teaching: check legality using an OUTSIDE simulator."""
    from corner import step
    P=[(0,0)]*3
    c=machine.start
    def view(label):
        compare(machine,P,c)
        print(f'{label:>6}  {c:6d}  '+ '  '.join(
            f'{x:03b}/{y:02x} -> {ans.permit:03b} {int(ans.publish)} {ans.reported:03b}'
            for (x,y),ans in zip(P,machine.read(c))))
    print('input    code     register/pending -> permit publish reported     (X, Y, Z)')
    view('reset')
    for t in actions:
        a,b=map(int,t.split('.'))
        if a not in range(3) or b not in range(12):raise ValueError(t)
        p=step(P[a],b)
        if p is None:raise ValueError(f'illegal physical action {t} at {P[a]}')
        c=machine.step(c,a,b)
        P[a]=p
        view(t)

EXAMPLE=['0.8','1.9','0.9','0.10','0.11','0.0','0.1','0.2','0.3','0.4','0.5','0.8','0.6','0.7']

def main():
    ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    sub=ap.add_subparsers(dest='cmd',required=True)
    for name in ('price','demo','build','run'):
        p=sub.add_parser(name)
        if name=='run':p.add_argument('--file',required=True)
        else:
            p.add_argument('--masks',type=bitmask,nargs=3,default=(0,0,0))
            p.add_argument('--width',type=int,default=3)
        if name=='build':p.add_argument('--output',required=True)
        if name in ('demo','build'):
            p.add_argument('--named',action='store_true')
            p.add_argument('--exe',help='reuse your compiled replay executable')
        if name=='run':p.add_argument('actions',nargs='*')
    a=ap.parse_args()
    if a.cmd=='price':
        for i in range(1,9):print(json.dumps(choose(i,a.masks)))
    elif a.cmd=='run':trace(Machine(a.file),a.actions)
    else:
        with tempfile.TemporaryDirectory()as folder:
            path=a.output if a.cmd=='build' else Path(folder)/'sample.bin'
            print(json.dumps(build(path,a.width,a.masks,a.named,a.exe)))
            if a.cmd=='demo':trace(Machine(path),EXAMPLE)
if __name__=='__main__':main()
