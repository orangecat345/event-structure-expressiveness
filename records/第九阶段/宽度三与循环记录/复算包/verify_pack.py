"""Integrity and independent replay from an extracted research package.
Offline. Standard payload replay uses local Icarus. No EDA archives or updating of evidence.
"""
from pathlib import Path
import os,sys,subprocess,hashlib,argparse,re,time
HERE=Path(__file__).resolve().parent
Q=HERE.parent
ROOT=Q.parents[1]
PARTS={
    'cycles':'.','single':'单起点','rate':'恢复边界','history':'纸带','time':'时差观察',
    'pins':'时差观察/一皮秒','contract':'时差观察/一皮秒/准入','bits':'分开判断',
    'menu':'备选方案','five':'备选方案/五路','next':'备选方案/七十六','cross':'备选方案/三色',
    'grid':'备选方案/十二格',
    'swap':'备选方案/换路不变','join':'合流计数','cells':'合流计数/逐位',
    'three':'合流计数/逐位/三路上限','payload':'合流计数/逐位/三路上限/带数据'}
def require(ok,*msg):
    if not ok:raise ValueError(*msg)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def links(p):
    for path in re.findall(r'\]\(([^ )\r\n]+)',p.read_text('utf8')):
        if '://'in path or path.startswith(('#','mailto:')):continue
        yield (p.parent/path.split('#')[0]).resolve()
def in_pack():
    return (ROOT/'SHA256SUMS.txt').is_file()and(ROOT/'复算.py').is_file()
def integrity():
    require(in_pack(),'extract the entire archive first')
    seen=set()
    manifest=(ROOT/'SHA256SUMS.txt').read_text('utf8')
    for line in manifest.splitlines():
        s,n=line.split('  ',1)
        f=(ROOT/n).resolve()
        require(f.is_relative_to(ROOT)and f not in seen and f.is_file(),n)
        require(sha(f)==s,'checksum mismatch',n)
        seen.add(f)
    count=0
    for d in list(PARTS.values())+['复算包']:
        for p in (Q/d).glob('*.md'):
            if p.resolve()not in seen:continue
            for f in links(p):
                require(f in seen or f.is_dir()and any(z.is_relative_to(f)for z in seen),'missing link',p.name,f)
                count+=1
    for n in ['校订本/output/pdf/分析事件结构.pdf','校订本/output/pdf/随书练习纸.pdf',
              '校订本/output/分析事件结构·互动读本.html','研究地图.md','LICENSE','复算包/verify_pack.py']:
        require(Q/n in seen,n)
    print('SHA-256 OK',len(seen),'files,',count,'local research links',flush=True)
def environment():
    env={**os.environ,'PYTHONUTF8':'1','PYTHONIOENCODING':'utf-8','PYTHONDONTWRITEBYTECODE':'1',
       'CYCLE_RESEARCH':str(Q.parent/'事件结构谱分类'/'合成算术上同调'),
       'STRICT_RESEARCH':str(ROOT/'第八阶段'/'expressiveness')}
    for k in ('PYTHONPATH','PYTHONHOME','PYTHONOPTIMIZE','LEAN_PATH','WM2_PINS','WM2_ARCHIVE','BD_EDA_HOST'):env.pop(k,None)
    return env
def replay(selected,full):
    start=time.monotonic()
    for label in selected:
        p=Q/PARTS[label]
        require((p/'verify.py').is_file(),'no verifier',label)
        cmd=[sys.executable,'-X','utf8','-B','verify.py']
        if not full and label not in ('menu','five'):cmd+=['--quick']
        print('\n>>',label,' '.join(cmd[4:]),flush=True)
        subprocess.run(cmd,cwd=p,env=environment(),check=True)
        print('OK',label,'elapsed',round(time.monotonic()-start),'s',flush=True)
    print('PASS',len(selected),'modules,','standard'if full else 'quick',flush=True)
def main():
    require(sys.version_info>=(3,11)and __debug__,'Python >= 3.11 without -O')
    labels=[k for k,p in PARTS.items()if (Q/p/'verify.py').is_file()]
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--hashes',action='store_true',help='manifest and local research links only')
    g.add_argument('--full',action='store_true',help='standard local proofs, also needs Lean 4, g++ and Icarus for payload')
    p.add_argument('--only',choices=labels,nargs='+')
    a=p.parse_args()
    if a.hashes and a.only:p.error('--only requires a replay')
    if in_pack():integrity()
    else:
        require(not a.hashes,'run from an unpacked copy to check the manifest')
        print('Source tree only. Package integrity not checked.',flush=True)
    if not a.hashes:
        replay(a.only or labels,a.full)
        if in_pack():integrity()
if __name__=='__main__':main()
