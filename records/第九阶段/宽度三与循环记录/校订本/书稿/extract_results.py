"""可选。只读项目中既有数字，生成随书的小型复核数据。运行时显式指定 Guard 根目录。"""
from pathlib import Path
import argparse,csv,hashlib,json
SRC=Path(__file__).resolve().parent
V=['raw','phase','aset0d0','set0d0','aset3d0','sete6p2']
C=['ssg_v0p81_-40c','ssg_v0p81_125c','ffg_v0p99_-40c','ffg_v0p99_125c']
def extract(base):
    src=base/'第九阶段'/'两路WaitMerge闭环'/'results'
    identifiers={}
    def read(fn):
        path=src/fn;raw=path.read_bytes()
        identifiers[fn]=hashlib.sha256(raw).hexdigest()
        if fn.endswith('.json'):return json.loads(raw.decode('utf-8-sig'))
        return list(csv.DictReader(raw.decode('utf-8-sig').splitlines()))
    area=read('area.csv');a={r['name']:float(r['area']) for r in area}
    assert len(a)==len(area)==283
    def subset(fn,fields,name='variant'):
        values=read(fn+'.csv')
        result={}
        for v in V:
            result[v]={}
            for c in C:
                chosen=[r for r in values if r[name]==v and r['corner']==c]
                assert len(chosen)==1
                r=chosen[0]
                result[v][c]={k:json.loads(r[k]) if r[k] else None for k in fields.split()}
        return result
    independent=subset('r06','area n bad multi take_twice clean_duplicate margin to_fire')
    streams=subset('r09','batches failures offered timeouts')
    reentry=subset('r13','rows fail negative_count negative_bad nonnegative_bad min_safe_grid','name')
    vcd=read('r06-vcd.json')['cuts'][C[0]]
    example={v:{k:vcd[v]['500']['intervals'][k] for k in ['req0','req1','notify','take','outgoing','returned','ack']} for v in ['raw','aset0d0','set0d0']}
    bd=read('r06-bounds.json')[C[3]]
    bounds={v:{k:bd[v][k] for k in 'ck_rise oa_rise oa_fall buf ck_limit W min_width_bound margin_bound measured_margin'.split()} for v in ['aset0d0','set0d0']}
    ref=read('refinement.json')
    model={k:ref['code']['set0d0'][k] for k in 'ok pairs abstract_states edges silent_cycle'.split()}
    model['mutations']={k:v['ok'] for k,v in ref['mutations'].items()}
    return {'说明':'第 23、24 课教学摘录。时间使用 ps，面积使用 μm²。CSV 的 rtl 行不进入 PVT 统计。原表 SHA-256 指纹仅用于识别输入版本。',
      '原件指纹':identifiers,'独立核心面积':{v:a[v] for v in V},'普查面积升序':sorted(a.values()),
      '四角单组':independent,'连续流':streams,'提前重入':reentry,'慢冷角错开500':example,
      '快热角脉宽':bounds,'加缓冲版有限模型':model}
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path,help='含第九阶段文件夹的 Guard 根目录')
    parser.add_argument('--write',action='store_true',help='明确要求更新副本。默认只比较。')
    args=parser.parse_args()
    out=SRC/'随书数据.json'
    doc=extract(args.root)
    if args.write:
        out.write_text(json.dumps(doc,indent=1,ensure_ascii=False)+'\n',encoding='utf8',newline='\n')
        print(out.name,out.stat().st_size,'bytes')
    else:
        assert doc==json.loads(out.read_text('utf8')),'本地记录和随书副本不同，请逐项复核版本。'
        print('随书数据与七份原始记录一致。')
