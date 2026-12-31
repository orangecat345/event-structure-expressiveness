"""Whitelist research files and verify a deterministic local ZIP.
Run only in the source tree. --test extracts a fresh, isolated copy.
"""
from verify_pack import HERE,Q,ROOT,PARTS,links,require,sha,in_pack
from pathlib import Path
import json,os,hashlib,zipfile,re,sys,subprocess,tempfile,argparse
NAME='分析事件结构·研究复算'
D=Q.parent/'事件结构谱分类'/'合成算术上同调'
PRE=ROOT/'第八阶段'/'expressiveness'
EXT={'.md','.py','.cpp','.hpp','.lean','.sh','.sv','.json','.xz'}
STORED={'.json','.xz','.mem','.txt','.jsonl'}
SKIP={'探索','local','scratch','tmp','__pycache__','.git','runs'}
ENTRY="""# 分析事件结构

Y.jinyu · LZU Async lab

1. [从三张卡开始上课](第九阶段/宽度三与循环记录/校订本/先读我.md)　[直接打开互动读本](第九阶段/宽度三与循环记录/校订本/output/分析事件结构·互动读本.html)
2. [翻课本](第九阶段/宽度三与循环记录/校订本/output/pdf/分析事件结构.pdf)　[打印练习纸](第九阶段/宽度三与循环记录/校订本/output/pdf/随书练习纸.pdf)
3. [回到实际电路与研究地图](第九阶段/宽度三与循环记录/研究地图.md)
4. [自己复算一次](第九阶段/宽度三与循环记录/复算包/README.md)

课本可以离线阅读。检查文件先执行 python -B 复算.py --hashes。保留目录层级，核对数据不需要上网登录。

[许可声明](LICENSE)
"""
LAUNCH="""from pathlib import Path
import runpy
runpy.run_path(str(Path(__file__).resolve().parent/'第九阶段'/'宽度三与循环记录'/'复算包'/'verify_pack.py'),run_name='__main__')
"""
def digest(data):return hashlib.sha256(data).hexdigest()
def input_files():
    paths=set()
    def include(p):
        p=p.resolve()
        require(p.is_file()and p.is_relative_to(ROOT)and not SKIP.intersection(p.relative_to(ROOT).parts),p)
        require(p.suffix in EXT|STORED|{'.css','.js','.tpl','.html','.pdf'}or p.name=='LICENSE',p)
        paths.add(p)
    for f in [Q/'LICENSE',PRE/'LICENSE']:include(f)
    for d in list(PARTS.values())+['复算包']:
        p=Q/d
        for f in sorted(p.iterdir()):
            if not f.is_file()or f.suffix not in EXT:continue
            if f.suffix=='.sv':require(f.name.endswith('.steps.sv'),f)
            include(f)
            if f.suffix=='.md':
                for q in links(f):
                    if q.is_relative_to(Q):continue
                    require(q.is_relative_to(D)or q.is_relative_to(PRE),q)
                    include(q)
        for f in (p/'evidence').rglob('*'):
            if f.is_file():
                require(f.suffix in STORED,f)
                include(f)
    for f in (Q/'tables').glob('*.txt'):include(f)
    for s,h in json.loads((Q/'evidence'/'verified.json').read_bytes())['inputs'].items():
        if s.startswith('reference/'):
            f=D/s[len('reference/'):]
            require(sha(f)==h,f)
            include(f)
    for q in (PRE/'lift').iterdir():
        if q.is_file()and q.suffix in {'.py','.cpp','.md','.lean','.txt'}:include(q)
    b=Q/'校订本'
    with zipfile.ZipFile(b/'output'/'分析事件结构·全套资料.zip')as z:
        lines=z.read('分析事件结构/SHA256SUMS.txt').decode('utf8').splitlines()
        require(len(lines)+1==len(z.namelist()))
        for line in lines:
            h,s=line.split('  ',1)
            f=(b/s).resolve()
            require(f.is_relative_to(b)and sha(f)==h==digest(z.read('分析事件结构/'+s)),f)
            include(f)
    return paths
def build(dst):
    paths=input_files()
    files={p.relative_to(ROOT).as_posix():p.read_bytes()for p in paths}
    files.update({'从这里开始.md':ENTRY.encode(),'复算.py':LAUNCH.encode(),'LICENSE':(Q/'LICENSE').read_bytes()})
    for f in links(Q/'研究地图.md'):
        require(f.relative_to(ROOT).as_posix()in files,f)
    for m,b in files.items():
        if m.endswith(('.py','.md','.sh','.cpp','.hpp','.sv','.json','.txt','.lean')):
            require(not re.search(rb'(?i)-----BEGIN (?:RSA |OPENSSH )?PRIVATE KEY-----|gh[pousr]_[\w]{30,}|AKIA[A-Z0-9]{16}',b),m)
    files['SHA256SUMS.txt']=''.join(digest(files[k])+'  '+k+'\n'for k in sorted(files)).encode()
    dst.parent.mkdir(parents=True,exist_ok=True)
    temp=dst.with_suffix('.part')
    with zipfile.ZipFile(temp,'w')as z:
        for k,v in sorted(files.items()):
            d=zipfile.ZipInfo(NAME+'/'+k,(2026,12,30,0,0,0))
            d.create_system=3;d.external_attr=0o100644<<16
            z.writestr(d,v,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(temp)as z:
        require(not z.testzip()and len(z.namelist())==len(files))
        for s,v in files.items():require(v==z.read(NAME+'/'+s),s)
    os.replace(temp,dst)
    print('ZIP',len(files),dst.stat().st_size,sha(dst),flush=True)
def test(dst,full=False,only=()):
    with tempfile.TemporaryDirectory(prefix='aes-')as tmp:
        with zipfile.ZipFile(dst)as z:
            for f in z.namelist():
                require((Path(tmp)/f).resolve().is_relative_to(Path(tmp).resolve()/NAME),f)
            z.extractall(tmp)
        p=Path(tmp)/NAME
        cmd=[sys.executable,'-X','utf8','-B','复算.py']
        cwd=dict(cwd=p,env={**os.environ,'PYTHONIOENCODING':'utf-8','PYTHONUTF8':'1'})
        subprocess.run(cmd+['--hashes'],check=True,**cwd)
        neg=p/'第九阶段'/'宽度三与循环记录'/'tables'/'w3.txt'
        data=neg.read_bytes()
        neg.write_bytes(data+b'0')
        r=subprocess.run(cmd+['--hashes'],capture_output=True,**cwd)
        require(r.returncode and b'checksum mismatch'in r.stderr and b'w3.txt'in r.stderr,'negative control failed')
        neg.write_bytes(data)
        print('Detected altered table',flush=True)
        subprocess.run(cmd+(['--full']if full else[])+(['--only',*only]if only else[]),check=True,**cwd)
def main():
    require(not in_pack(),'use the source tree')
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--test',action='store_true')
    a.add_argument('--full',action='store_true')
    a.add_argument('--only',nargs='+',choices=PARTS)
    a.add_argument('--repeat',action='store_true')
    x=a.parse_args();dst=HERE/(NAME+'.zip')
    build(dst)
    if x.repeat:
        with tempfile.TemporaryDirectory()as tmp:
            r=Path(tmp)/dst.name
            build(r);require(sha(r)==sha(dst))
    if x.test or x.full or x.only:test(dst,x.full,x.only)
if __name__=='__main__':main()
