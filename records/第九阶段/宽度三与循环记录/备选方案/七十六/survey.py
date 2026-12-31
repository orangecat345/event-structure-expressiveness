"""Full size-38 layer search. Per-batch compressed outputs can be resumed.
The first 324 representatives are smaller, and need more splits per root.
"""
from pathlib import Path
import os,sys,tempfile,subprocess,argparse,time,hashlib,platform,lzma,concurrent.futures
H=Path(__file__).resolve().parent
K=H.parent;F=K/'五路';E=H/'evidence'
sys.path.insert(0,str(F))
import enumerate36 as A
import orbit as O
from library import need,encode
def compile_cpp(name,tmp):
    out=Path(tmp)/(name+('.exe'if os.name=='nt'else''))
    flags=['-std=c++14','-O3','-Wall','-Wextra','-fmax-errors=1']
    if os.name=='nt':flags.append('-static')
    if platform.machine().lower()in ('x86_64','amd64'):flags.append('-march=native')
    if name=='dual57'and os.name=='nt'and '-march=native'in flags:flags.append('-mno-avx512f')
    r=subprocess.run([os.getenv('CXX','g++'),*flags,str(H/(name+'.cpp')),'-o',str(out)],capture_output=True,timeout=300)
    need(not r.returncode and not r.stderr,r.stderr[-1200:])
    return out
def compress(b,path):
    p=path.with_suffix('.part')
    with lzma.open(p,'wb',preset=2)as f:f.write(b)
    os.replace(p,path)
def generate(exe,temp,jobs,section='all',resume=False):
    roots=(F/'evidence'/'roots.txt').read_bytes()
    src=H/'complete38.cpp'
    code=hashlib.sha256(src.read_bytes()+roots).hexdigest()[:12]
    archive=temp/code;archive.mkdir(parents=True,exist_ok=True)
    lines=roots.splitlines(keepends=True)
    need(len(lines)==13362 and 1<=jobs<=16)
    work=[(a,b)for a,b in [(0,1),(1,15),(15,324),(324,len(lines))] if
          section=='all'or section=='big'and a==324 or section=='base'and a<324]
    tasks=[(i,min(i+(1 if a<324 else 8),b))for a,b in work for i in range(a,b,1 if a<324 else 8)]
    start=time.monotonic()
    def one(row):
        i,j=row
        file=archive/('%05d.xz'%i)
        if not file.exists()or not resume:
            r=subprocess.run([str(exe),'15','18','38'],input=b''.join(lines[i:j]),capture_output=True,timeout=36000)
            need(not r.returncode and not r.stderr,r.stderr[-700:])
            compress(r.stdout.replace(b'\r\n',b'\n'),file)
        x=lzma.decompress(file.read_bytes())
        need(x.endswith(b'\n')and len(x.splitlines())>=2*(j-i))
        return file
    print('split',section,len(tasks),jobs,code,flush=True)
    out=[]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
        for k,p in enumerate(pool.map(one,tasks)):
            out.append(p)
            if k%40==0:print(k,len(tasks),'elapsed',round(time.monotonic()-start),flush=True)
    return out
def collect(files,dest):
    p=dest.with_suffix('.part')
    with lzma.open(p,'wb',preset=4)as f:
        for path in files:f.write(lzma.decompress(path.read_bytes()))
    os.replace(p,dest)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('section',choices=['big','base','all'])
    parser.add_argument('--jobs',type=int,default=3)
    parser.add_argument('--resume',action='store_true')
    opt=parser.parse_args()
    with tempfile.TemporaryDirectory()as tmp:
        paths=generate(compile_cpp('complete38',tmp),K/'scratch'/'solve38',opt.jobs,opt.section,opt.resume)
        collect(paths,E/('sweep38-'+opt.section+'.xz'))
        print('Finished',len(paths))
