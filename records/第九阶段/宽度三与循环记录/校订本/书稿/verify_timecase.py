"""Numerical checks for pp. 220–244 from the self-contained extracts.
No VCS or engineering files needed. The full protocol and grid proofs live
with the research records, not in this abridged classroom check.
"""
import json,hashlib
from itertools import product,combinations
from functools import lru_cache
from decimal import Decimal
from catalog import serial,SRC,KEYS
from verify_supplement import lines
def divisions(xs):
    if not xs:
        yield ()
        return
    for rest in divisions(xs[1:]):
        yield ((xs[0],),)+rest
        for i in range(len(rest)):
            yield rest[:i]+((xs[0],)+rest[i],)+rest[i+1:]
def rates(d):
    # For each allowed group of corners join exactly the changes invisible
    # under the time cut. A stable input is represented by d=0.
    parts=list(divisions(tuple(range(4))))
    assert len(set(parts))==len(parts)==15
    for binary,task in enumerate(('fine','binary')):
        steps=[(a,z[:2-binary])for a,z in d['boundary']]
        for h in range(97):
            @lru_cache(None)
            def price(sub):
                intervals=[]
                for i,c in enumerate(steps):
                    if i//2 not in sub:continue
                    deadline=c[0]-h
                    lo=deadline+1
                    for t in c[1]:
                        if t>lo:intervals.append((t-1,t))
                    intervals.append((0,max(lo,c[1][0])))
                # Minimum number of real cut points stabbing (left,right].
                last=0;count=1
                for a,b in sorted(intervals,key=lambda t:t[1]):
                    if last<=a:count+=1;last=b
                return count
            actual=[min(max(price(k)for k in p)for p in parts if len(p)<=size)for size in (1,2,4)]
            (r,)=[v for v in d['turns'][task]if v[0]<=h<=v[1]]
            assert actual==r[2:],(task,h,r,actual)
            if h==43:
                assert actual==([9,5,3] if binary else [17,9,5])
                if not binary:
                    for b,x in enumerate(actual):
                        bits=(x**3-1).bit_length()
                        assert lines('vprice')[b]==[str(b),f'{x} × {x} × {x} ＝ {x**3}',str(bits),str(bits+b)]
    nums=sorted(a for lag,p in d['boundary']for a in p)
    eq=[t[1]for t in KEYS['vjoint'].blocks if t[0]=='eq']
    chain=[int(a)for s in eq for a in s.split()]
    assert chain==[0]+[t-1 for t in nums[1:]]+[nums[-1]]
    # Checking every pair also certifies all common-corner lengths, by
    # choosing the earliest nonzero disagreement and its witnessing row.
    for i,j in combinations(chain,2):
        lag,z=next(r for r in d['boundary']if (i+1 if i else nums[0]) in r[1])
        assert (not i or i>lag-43) and j>lag-43
        assert sum(i>=t for t in z)<sum(j>=t for t in z)
def verify():
    assert [serial(n)for n in ('vspace','vclock','vjoint','vmatch','vchoice','vanswer','mslip')]==[220,226,229,231,240,244,245]
    payload=(SRC/'时差复验.json').read_bytes()
    assert hashlib.sha256(payload).hexdigest()=='de7795532ec14100aa002750a2c4d9048ddc5b176c0979bc951f9ebb6cccfd41'
    d=json.loads(payload);old=json.loads((SRC/'时差数据.json').read_bytes())
    assert [r[2:] for r in d['space']]==[[1200,500,500,700,500,'1'],[1200,1000,1000,200,1000,'2']]
    for r,v in zip(d['cards'],lines('vfour')):
        assert r[2]-r[3]==r[5]and min(r[3:5])==r[6]
        assert v[1:]==[str(r[5]),str(r[6]),'通过' if r[7]=='1'else'未通过']
    z=d['cards']
    cuts=[{i for i,r in enumerate(z)if (r[f]>=t)!=(z[-1][f]>=t)}for f in(5,6)for t in {r[f]for r in z}]
    assert min(k for k in (1,2,3)if any(len(set().union(*a))==3 for a in combinations(cuts,k)))==3
    for c,a in enumerate(d['samples']):
        assert len(a)==1501
        w=d['stages'][c][0]
        for s in range(-750,751,25):
            r=old[d['corners'][c]]['raw'][(s+4000)//25]
            y=a[s+750]
            assert r[1:4]==[s,w,w]and r[-1]==y[2]
            assert y[3]==[r[4],r[4]+r[5]]+([r[6],r[6]+r[7]]if r[6]>=0 else [])
            assert y[2]=='?'or r[8]==r[9]==len(y[4])
    assert [d['samples'][0][750+j][2]for j in(375,385,386,405,406)]==['1','1','?','?','2']
    assert [r['change']for r in d['pair']]==[[[603,'0']],[[604,'0']],[]]
    assert all(r['notify']==[[601,'1'],[2609,'0']]for r in d['pair'])
    assert [r['capture'][0]for r in d['pair']]==[[782,'x'],[778,'1'],[778,'1']]
    assert [r['answer']for r in d['pair']]==['?','D','1']
    assert [[int(x)for x in r[2:]]for r in lines('vtable')]==[[k,*z]for k,z in d['boundary']]
    rates(d)
    a=d['samples'][2];assert a[907]==['1',[101,380],'2',[100,214,258,372],[205,61685]]
    assert d['case']['back']['Z']==[[100,'1'],[214,'0'],[258,'1'],[372,'0']]
    for k,l,r,t,f,u,L,H in [(0,164,244,346,33,44,45,63),(2,156,238,339,32,43,44,62)]:
        assert t+f-215==l
        assert [j for j in range(751)if len(a[750+j][k+1])==4]==list(range(l,r+1))
        assert [j for j in range(751)if a[750+j][k]=='2']==list(range(l+L-u,r-H+f+1))
        for j in range(140,177):
            q=a[750+j][k+1]
            if len(q)==4:assert q[1:3]==[t-j+f,215+u]
            else:assert t-j+f>215
    m=d['choice'];i=m['w'].index(181)
    assert m['n']==27*4*4 and len(m['w'])==10 and len(m['d'])==25
    for kind,x in m['tabs'].items():
        for j,r in enumerate(x):
            for k,codes in enumerate(r):
                assert len(set(codes))==len(codes) and codes==sorted(codes,key=lambda x:(Decimal(m['labels'][x][1]),x))
                if k:assert set(codes)<=set(r[k-1])
                if j:assert set(codes)>=set(x[j-1][k])
                assert set(m['tabs']['plus_replay'][j][k])<=set(m['tabs']['both'][j][k])<=set(m['tabs']['pins'][j][k])
    for lag,count,name,area in lines('vchoice'):
        g=m['tabs']['both'][i][m['d'].index(int(lag))]
        assert len(g)==int(count)
        assert [name,area]==(m['labels'][g[0]][:2]if g else ['无','—'])
    assert not m['tabs']['plus_replay'][i][m['d'].index(72)]
    assert d['miss']['drive']==dict(width=181,skew=-128,x=0,y=0,change=72)
    assert d['miss']['label']=='?'and d['miss']['sample']['rises']==1
    for key,w,t,label in [('stable',121,-1,'1'),('joint',121,72,'1'),('wide',2000,72,'?')]:
        a=d['split'][key]
        assert a['corner']==2 and a['drive']==dict(width=w,skew=-120,x=0,y=0,change=t)and a['label']==label
    for row,key in zip(lines('vcheck'),('stable','thin','late')):
        x=d['prediction'][key];counts=[x.get(k*2,0)for k in '12?MD']
        assert sum(counts)==sum(x.values())==16384 and counts==list(map(int,row[1:]))
    assert d['results']['total']==d['results']['both']==49152 and d['results']['unresolved']==11081
    print('第 220–244 页　4 张卡、244 对重合波形、194 行反馈价、136 对分离证人、两套窗口、750 项选型与预测总表复算通过。')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('需要启用断言')
    verify()
