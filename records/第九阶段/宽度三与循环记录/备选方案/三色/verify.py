"""Audit the necessary crossing constraints at 77. Standard mode
also rebuilds the 38-point compatibility search with new labels.
"""
from check import *
from importlib.util import module_from_spec,spec_from_file_location
from survey import encode
import hashlib,json,argparse
spec=spec_from_file_location('previous',P/'verify.py')
previous=module_from_spec(spec)
spec.loader.exec_module(previous)
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    f=[p for p in HERE.iterdir()if p.suffix in ('.cpp','.hpp','.py','.lean')]
    f+=[p for p in E.iterdir()if p!=LOCK and p.is_file()]
    f+=[P/'grid.hpp',P/'verify.py',P/'survey.py',P/'scores.py',P/'batch.py',
        P/'evidence'/'minimal38.txt',P/'evidence'/'checks.json',F/'orbit.py']
    need(previous.sources()==json.loads((P/'evidence'/'checks.json').read_bytes())['sources'])
    return {Path(os.path.relpath(p,HERE)).as_posix():sha(p)for p in f}
def shapes():
    from itertools import combinations_with_replacement as chain
    ok=[]
    for a,b,c in chain(range(57),3):
        if a+b<35 or a+b+c>56 or a+c<38:continue
        need(b==18 and a+c==38 and a+b<=36)
        for t in range(35,a+b+1):
            need(all((t,i)in ((35,17),(35,18),(36,18))for i in range(t-18,19)))
        ok.append((a,b,c))
    need(ok==[(17,18,21),(18,18,20)])
    return [q for q in chain(range(21),4)if sum(q)==77 and q[0]+q[1]>=35 and q[0]+q[2]>=38]
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--quick',action='store_true')
    group.add_argument('--write',action='store_true')
    a=parser.parse_args()
    need(__debug__)
    if not a.write:need(json.loads(LOCK.read_bytes())['sources']==sources())
    masks=cards()
    need(len(masks)==len(set(masks))==33003)
    out=dict(shapes=shapes(),bounds=[78,85])
    need(out['shapes']==[(18,19,20,20),(19,19,19,20)])
    f=E/'cross.txt'
    with tempfile.TemporaryDirectory()as d:
        if not a.quick:
            exe=build(d)
            v=run(exe,masks)
            if a.write:f.write_bytes(v)
            need(f.read_bytes()==v)
        table=f.read_bytes()
        out['index'],result=rows(table)
        print('Crossing',out['index'],flush=True)
        out['common']=final_cert(masks,table,a.write)
        c=out['common']
        need(c['pairs']==733 and min(c['misses'])==98 and sum(c['misses'].values())==733)
        print('Compatible common layers',c['groups'],'outer pairs',c['pairs'],'fewest missed orders',min(c['misses']),flush=True)
        if not a.quick:
            out['relabel']=relabel(exe,masks,result)
            # Equally long lists may now be joined in a different order.
            # Compare all invariant counts. relabel() already compared
            # every final coloring, transported back point for point.
            for k,r in out['index'].items():
                v=out['relabel'][k]
                if k=='counts':
                    need(v[:3]+v[6:]==r[:3]+r[6:])
                else:need(v==r)
            out['controls']=[control(exe,s)for s in range(10000,10005)]
            out['formal']=previous.formal('Crossing.lean',10,HERE)
    out['sources']=sources()
    if a.write:LOCK.write_bytes(encode(out))
    want=json.loads(LOCK.read_bytes())
    for k,q in json.loads(encode(out)).items():need(want[k]==q,k)
    if not a.quick:need(encode(out)==LOCK.read_bytes())
    print('PASS',sha(LOCK))
if __name__=='__main__':main()
