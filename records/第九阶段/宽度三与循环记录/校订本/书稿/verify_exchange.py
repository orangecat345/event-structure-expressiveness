"""第 245 到 276 页的课堂复算。带 --compare 时与相对路径下的研究档案逐笔比对。
普通读者只需运行此文件，无需 EDA 软件或服务器。
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import combinations,product
from fractions import Fraction as F
from decimal import Decimal
import ast,json,sys,lzma

S=Path(__file__).resolve().parent
DATA=S/'交付数据.json'
Q=S.parents[1]
Z=Q/'时差观察'/'一皮秒'/'准入'/'evidence'
K=Q/'备选方案'/'evidence'
def archive(source):
    with lzma.open(source,'rt',encoding='utf8')as f:
        for line in f:yield json.loads(line)

def extract():
    # 仅保存现场记录里选中的一小部分。不用模型外推未测的点。
    a=Z/'entry'/'captured.jsonl.xz'
    b=Z/'tilt'/'captured.jsonl.xz'
    p=Z/'entry'/'probes.jsonl.xz'
    u=K/'plans.json';v=K/'library.json'
    sources={str(x.relative_to(Q).as_posix()):sha256(x.read_bytes()).hexdigest()for x in(a,b,p,u,v)}
    d={(c,n+1):row for c,n,row in archive(p)}
    assert len(d)==3072
    entry,tilt=[],[]
    for src in [a,b]:
        for c,r in archive(src):
            _,n,s,i,j,x,y,ch,L,W,L2,W2,up,down,tog,sampled,unk,prot,bad,warn=r
            if (x,y,ch)!=(0,0,-1):continue
            if src==a:
                if s or min(i,j)>96 or max(i,j)!=131:continue
            elif not(i in (131,132)and j==130 and 0<=s<=2):continue
            assert up==down and up in(0,1) and L2==W2==-1 and not prot
            label='?'if unk or warn else '1'if not bad else 'M'
            assert (not up)==(label=='M') and (label=='1')==bool(tog)
            assert bool(bad)==(label!='1')
            if src==b:
                tilt.append([c,i,s,n,label,L,W]);continue
            vcd=d[c,n]
            for h,w in [('I',i),('J',j)]:assert vcd['in'+h]==[[0,'1'],[w,'0']]
            # 归还也可能触发标志，截到本笔的归还开始之前。
            limit=vcd['ret'][0][0]
            def edge(k):
                tr=[(z,m)for z,m in vcd[k]if z<limit]
                assert [m for z,m in tr]==['1','0'][:len(tr)]
                return [z for z,m in tr]
            def flag(h):
                z=edge('flag'+h);assert len(z)<=1
                return z[0]if z else -1
            assert edge('notify')==([]if not up else [L,L+W])
            entry.append([c,int(j<i),min(i,j),n,label,L,W,flag('I'),flag('J'),edge('pathI'),edge('pathJ')])
    plans=json.loads(u.read_bytes())['frontier']
    req=json.loads(v.read_bytes())['pairs']
    orders={key:[r['P'],r['D'],r['B'],r['M']]for key,r in req.items()}
    return dict(sources=sources,entry=sorted(entry),tilt=sorted(tilt),orders=orders,
                frontier=[[z['peak'],z['total'],z['plans']]for z in plans])

def lab(v):
    rows=v['entry'];clock=v['tilt']
    assert [(c,i,w)for c,i,w,*_ in rows]==list(product(range(4),range(2),range(1,97)))
    assert [(c,i,s)for c,i,s,*_ in clock]==list(product(range(4),(131,132),range(3)))
    assert Counter(r[4]for r in rows)=={'1':527,'M':212,'?':29}
    assert Counter(r[4]for r in clock)=={'1':23,'?':1}
    for c,k,w,n,t,L,W,ia,ja,ip,jp in rows:
        a,b=(47,32,17,14)[c],(76,55,29,27)[c]
        assert ((ia,ja)[k]>=0)==(w>=a) and (ia,ja)[1-k]>=0
        assert bool((ip,jp)[k])==(w>=b) and len((ip,jp)[1-k])==2
        assert n==1+128*(w-1)+64*k+16
        assert (t=='M')==(w<a)==(L==W==-1)
        if not c and w>=a:assert (W>=139)==(t=='1')
    assert rows[45][3:]==[5777,'M',-1,-1,-1,142,[],[511,666]]
    assert rows[46][3:]==[5905,'1',601,140,142,142,[],[511,666]]
    assert [r[3:7]for r in rows[170:172]]==[[9553,'?',602,138],[9681,'1',601,139]]
    assert [r[3:]for r in clock[:3]]==[[2565,'1',601,139],[2569,'?',601,138],[2573,'1',600,140]]

def table():
    a=json.loads((S/'时差复验.json').read_bytes())['choice']
    price={i:int(Decimal(x[1])*1000)for i,x in enumerate(a['labels'])if x[3]is not None}
    orders={(a['w'][i],a['d'][j]):xs for i,row in enumerate(a['tabs']['both'])for j,xs in enumerate(row)if xs}
    return a,price,orders

def catalogues(v):
    a,price,orders=table()
    assert len(orders)==168 and list(price)==[0,1,2,3,6,12,13,16]
    ratio,extra={},{}
    for pair in combinations(price,2):
        if not all(set(pair)&set(xs)for xs in orders.values()):continue
        compare=[(min(price[i]for i in xs if i in pair),min(price[i]for i in xs))for xs in orders.values()]
        ratio[pair]=max(F(x,y)for x,y in compare)
        extra[pair]=max(x-y for x,y in compare)
    assert len(ratio)==7 and min(ratio.values())==F(133,81)
    assert [k for k,n in ratio.items()if n==min(ratio.values())]==[(2,12),(2,13)]
    assert min(extra.values())==12348 and min(extra,key=extra.get)==(2,16)
    labels=[3,6,12,13];unit=[price[k]for k in labels]
    assert unit==[8064,8190,11466,12978]
    assert set(v['orders'])=={'01','02','03','12','13','23'}
    for name,(p,d,b,m)in v['orders'].items():
        assert set(labels[int(i)]for i in name)=={i for i in orders[p,d]if price[i]<=b*1000 and a['labels'][i][-1]>=m}
    cost=lambda x:sum(unit[int(q)]for q in x)
    assert cost('0012')==35784
    assert [(p,s)for p,s,_ in v['frontier']]==[('45.864','1412.964'),('46.998','1391.418'),('47.124','1374.408')]
    for peak,total,data in v['frontier']:
        assert len(set(data))==len(data)==35
        assert max(map(cost,data))==1000*Decimal(peak) and sum(map(cost,data))==1000*Decimal(total)
        assert all(any(all(a in b for a,b in zip(plan,order))for plan in data)for order in product(v['orders'],repeat=4))
    for n in range(1,6):
        q={'3'*i+str(u)+'3'*(n-i-1)for i in range(n)for u in (1,2)}
        q.update(''.join(map(str,v))for v in product(range(3),repeat=n)if sum(v)%3==0)
        assert len(q)==3**(n-1)+2*n
        assert all(any(''.join(p)in q for p in product(*r))for r in product(v['orders'],repeat=n))

def tally():
    # 叠表题、四十路的半轮估计。
    t=set('00 12 13 21 23 31 32'.split());u=set('00 01 12 20 23 31 33'.split())
    pairs=[''.join(x)for x in combinations('0123',2)]
    f={p:{a+b for a,b in product(*p)}for p in product(pairs,repeat=2)}
    holes=lambda q:{k for k,w in f.items()if not w&q}
    assert not holes(t)and not holes(u) and len(t|u)==10
    assert ('03','13')in holes(t-{'31'})
    assert holes(t^u)=={('01','02'),('02','23'),('13','01')}
    assert not(f['02','23']&f['13','01'])
    assert all(holes((t^u)|{x+y})for x,y in product('0123',repeat=2))
    assert not holes((t^u)|{'02','10'})
    k=2**40
    assert 2**41<76*2**35<=2**42 and 6**40*F(2,3)**120<k and 61*k<2**46
    for n,expected,bits in [(1,79,7),(2,235,8),(3,553,10),(4,1207,11),(9,58009,16)]:
        assert 3**n+75*(2**n-1)+1==expected and (expected-1).bit_length()==bits
    assert 1+16+65*76==4957 and 77*75+1==5776 and 81+75*15==1206
    assert 1+16+65*14==927 and 2+15*62==932 and 1+16+65*16==1057
    feasible=[(x,y)for x,y in product(range(1,201),repeat=2)if min(x,y)>=52 and
              (x>=132 or y>=131)and 85<=x+33 and 85<=y+34 and 154<=min(239-85,240-85)]
    assert min((x+y,x,y)for x,y in feasible)==(183,52,131)
    assert min((x+2*y,x,y)for x,y in feasible)==(236,132,52)
    assert min(x+y for x,y in feasible if x==y)==262

def figures():
    from catalog import KEYS,serial
    from art import fig
    # 同名分支曾让抽屉图意外落到旧课，扫描两处插图分派，另核对实际生成的图。
    identifiers=[]
    for filename in ('art.py','cardsart.py'):
        for branch in ast.walk(ast.parse((S/filename).read_text('utf8'))):
            if not isinstance(branch,ast.If):continue
            node=branch.test
            if not isinstance(node,ast.Compare)or not isinstance(node.left,ast.Name)or node.left.id!='name':continue
            if not isinstance(node.ops[0],ast.Eq):continue
            key=node.comparators[0]
            if isinstance(key,ast.Constant):identifiers.append((filename,key.value))
    a={n for f,n in identifiers if f=='art.py'}
    b=[n for f,n in identifiers if f=='cardsart.py']+['twocores','baregrid']
    assert b and len(set(b))==len(b) and not a.intersection(b)
    for dest,name,alt in [('mproof','plandrawers','末'),('moverlap','twocores','31'),('mcommon','baregrid','不重叠')]:
        assert ('fig',name)in KEYS[dest].blocks
        assert alt in fig(name).alt.replace('最后一位','末位')
    assert '四个不同时间'in fig('drawers').alt
    assert [serial(k)for k in ('mslip','mwidth','mtip','mtest','manswer','mfive','end')]==[245,251,257,271,272,275,320]

def verify(compare=False):
    if not __debug__:raise RuntimeError('请不要禁用断言')
    v=json.loads(DATA.read_bytes())
    if compare:assert extract()==v
    lab(v);catalogues(v);tally();figures()
    print('交付补课通过。两轮共 792 条记录，28 对备库选择，3 个见证库，叠表和位数。')
if __name__=='__main__':
    if '--extract' in sys.argv:
        b=extract();lab(b);catalogues(b)
        DATA.write_text(json.dumps(b,ensure_ascii=False,sort_keys=True,separators=(',',':'))+'\n','utf8',newline='\n')
    verify('--compare'in sys.argv)
