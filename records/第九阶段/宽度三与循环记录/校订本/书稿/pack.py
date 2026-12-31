"""归档本书已生成的文件，校验归档内的散列值。Python 3.10+ 标准库。"""
import argparse,hashlib,os,tempfile,zipfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
BOOK='分析事件结构'
OUT=ROOT/'output'
PACK=OUT/(BOOK+'·全套资料.zip')
LIST='SHA256SUMS.txt'

def checksum(b):
    return hashlib.sha256(b).hexdigest()

def sources():
    paths=[ROOT/'先读我.md',OUT/(BOOK+'·互动读本.html'),OUT/'pdf'/(BOOK+'.pdf'),OUT/'pdf'/'随书练习纸.pdf']
    paths.extend(x for x in HERE.iterdir() if x.is_file() and (x.suffix in {'.py','.js','.css','.tpl','.md'} or x.name in {'LICENSE','requirements.txt','requirements-audit.txt','随书数据.json','研究实验.json','时差数据.json','时差复验.json','交付数据.json','分组与备卡.json','seven.json.xz'}))
    paths.extend((HERE/'正文').glob('*.md'))
    return sorted(paths,key=lambda p:p.relative_to(ROOT).as_posix())

def verify(path):
    with zipfile.ZipFile(path) as z:
        names=z.namelist()
        assert len(names)==len(set(names)) and z.testzip() is None
        listing=z.read(BOOK+'/'+LIST).decode('utf8').splitlines()
        expected={}
        for line in listing:
            dig,name=line.split('  ',1)
            assert all(v not in ('','.','..') for v in name.split('/'))
            assert chr(92) not in name and ':' not in name and name not in expected
            expected[name]=dig
        assert set(names)=={BOOK+'/'+n for n in [*expected,LIST]}
        for name,digest in expected.items():
            assert checksum(z.read(BOOK+'/'+name))==digest,name
        print('归档校验通过，共',len(expected),'份文件，另附一份相对路径清单。')

def save():
    files=sources()
    if any(p.is_symlink() or not p.is_file() or not p.stat().st_size for p in files):
        raise FileNotFoundError('请先生成三份成品，核对源文件。')
    work=tempfile.NamedTemporaryFile(prefix='aes-',suffix='.zip',dir=OUT,delete=False)
    tmp=Path(work.name)
    work.close()
    try:
        with zipfile.ZipFile(tmp,'w') as z:
            def add(name,b):
                rec=zipfile.ZipInfo(BOOK+'/'+name,date_time=(2026,12,30,0,0,0))
                rec.create_system=3
                rec.external_attr=0o100644<<16
                z.writestr(rec,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
            manifest=[]
            for f in files:
                b=f.read_bytes()
                name=f.relative_to(ROOT).as_posix()
                add(name,b)
                manifest.append(checksum(b)+'  '+name+'\n')
            add(LIST,''.join(manifest).encode('utf8'))
        verify(tmp)
        os.replace(tmp,PACK)
        print(PACK.name,PACK.stat().st_size,'bytes',checksum(PACK.read_bytes()))
    finally:
        tmp.unlink(missing_ok=True)

def check_files():
    listing=ROOT/LIST
    if listing.exists():
        lines=listing.read_text('utf8').splitlines()
        targets={p.relative_to(ROOT).as_posix():p for p in sources()}
        count=0
        for line in lines:
            dig,name=line.split('  ',1)
            assert name in targets and checksum(targets.pop(name).read_bytes())==dig,name
            count+=1
        assert not targets,sorted(targets)
        print('已核对解压清单中的',count,'份文件。')
    elif PACK.is_file():
        verify(PACK)
    else:
        raise FileNotFoundError('本目录上一级未找到解压清单或全套资料包。')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('不能使用 -O 关闭断言。')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check',action='store_true',help='核对解压后的文件，或直接检查已有的压缩包。')
    if ap.parse_args().check:
        check_files()
    else:
        save()
