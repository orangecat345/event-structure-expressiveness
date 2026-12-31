"""课本 277 至 319 页。离线独立核对例子，--compare 另对照研究目录的原表。"""
from collections import Counter
from itertools import combinations, product, permutations
import json, sys
from catalog import SRC, PAGES, KEYS, serial

DATA=SRC/'分组与备卡.json'
LIST=[''.join(x) for x in combinations('0123',2)]
EXPAND=('00 11 22','01 12 20','02 10 21','33')
LOW=19_590_748_675_898_400
HIGH=34_543_415_518_614_110

def rows(k):
    return next(b[2] for b in KEYS[k].blocks if b[0]=='tab')[1:]

def bound(n,x,y):
    # K>A/B means K>=floor(A/B)+1. Bits for that many codes.
    return (x**n//y**n).bit_length()

def group(n):
    """独立按三的余数计算。"""
    if n<2:return n+1
    k,m=divmod(n,3)
    if not m:return 5**k
    if m==1:return 9*5**(k-1)
    return 3*5**k

def term(n,b):
    return ((1+2**(b-1))*group(n-b),2**(b-1)*group(n-b))

def prices(n,q):
    return [k+(q-1)*r for k,r in [term(n,b)for b in range(min(n,3),0,-1)]]

def key(s):
    return ''.join(str(a^b)for a,b in zip(s,s[1:]))+str(int(any(s)))

def control():
    # 取所有一位函数。每个写者对旧 0、旧 1 各作一次判定。
    def run(fs,order):
        v=0
        for i in order:v=fs[i][v]
        return v
    for n in (1,2,3):
        records=set()
        for fs in product(tuple(product((0,1),repeat=2)),repeat=n):
            table=[]
            for s in product((0,1),repeat=n):
                seq=[j for j,t in enumerate(s) if t]
                states={run(fs,row)for row in permutations(seq)}
                if len(states)>1:break
                table.append(states.pop())
            else:records.add(tuple(table))
        exact={tuple(f(sum(x&y for x,y in zip(s,m)))for s in product([0,1],repeat=n))
               for m in product([0,1],repeat=n)for f in (lambda z:z%2,lambda z:int(z>0))}
        assert records==exact
        entries=Counter(key(x)for x in product((0,1),repeat=n))
        assert len(entries)==group(n) and entries['0'*(n-1)+'1']==1
        if n==3:
            assert [r[-1]for r in rows('nthree')]==['000','101','111','011','001']
            for row,(u,v)in zip(rows('nthree'),[(0,0),(1,6),(2,5),(4,3),(7,7)],strict=True):
                assert all(key([(w>>i)&1 for i in range(3)])==row[-1] for w in (u,v))
            assert len(records)==12 and all(len(t)==8 for t in records)
            for candidate in range(1<<len(records)):
                active=[j for j in range(len(records))if candidate>>j&1]
                codes=[tuple(t[j]for j in active)for t in zip(*sorted(records))]
                if codes.count(codes[-1])==1:assert len(set(codes))>=5
    assert [int(q)for q in rows('nbudget')[0][1:]]==[group(n)for n in range(1,8)]
    assert [int(q)for q in rows('nbudget')[1][1:]]==[1,2,3,7,14,25,45]
    for n in range(1,25):
        assert group(n)==min(prices(n,1))
        if n>1:
            k=n//3
            if k>=2 and n%3==0:assert 27*5**(k-2)*25==group(n)*27
    assert group(9)<=128<135
    # 逐项生成构造到九路的可达照片，独立检查圈数。
    for n in range(1,10):
        for b in range(1,min(n,3)+1):
            m=n-b;sizes=[b]+([1] if m==1 else [2,2]+[3]*((m-4)//3) if m%3==1 else [2]*(m%3//2)+[3]*(m//3))
            assert sum(sizes)==n
            def join(s):
                return tuple(key(s[sum(sizes[:i]):sum(sizes[:i+1])])for i in range(len(sizes)))
            labels={s:join(s)for s in product([0,1],repeat=n)}
            chosen={t for s,t in labels.items()if s[0]}
            k,r=term(n,b)
            assert (len(set(labels.values())),len(chosen))==(k,r)
            for q in (1,2,3,4,8,16,256):
                states={(x,y)for x in set(labels.values())for y in (range(q)if x in chosen else [0])}
                assert len(states)==k+(q-1)*r
    assert [list(map(int,r[1:]))for r in rows('nfour')]==[[25,20,25,45,85],[27,18,27,45,81],[30,15,30,45,75]]
    assert prices(2,4)==[9,10] and prices(6,2)==[45]*3 and prices(6,4)==[85,81,75]
    assert prices(6,256)==[5125,4617,3855] and prices(9,256)==[25625,23085,19275]
    assert 2**11<3855<2**12<4617<5125<2**13
    assert [75+y for y in [1,4]]==[76,79]
    assert (2+4+256)*(4*11+6*259+6*2819)==4850144
    print('第 277–300 页　重建一位读写与三人下界，检查 1 到 9 路构造、控制码和数据配对。')

def witness():
    orig={''.join(w) for w in product('012',repeat=4)if sum(map(int,w))%3==0}
    orig|={s*'3'+x+(3-s)*'3'for s in range(4)for x in '12'}
    four={w[:3]+str((int(w[-1])+1)%4) for w in orig}
    assert len(four)==35 and Counter(w[-1]for w in four)==dict(zip('0123',(6,9,10,10)))
    five={w[:3]+x for w in four for x in EXPAND[int(w[-1])].split()}
    assert len(five)==85 and {'00133','00001','00012','00020'}<=five
    return four,five

def project(a,b):
    return ''.join(str(i)for i,line in enumerate(EXPAND)if any(x in a and y in b for x,y in line.split()))

def offered(deck,n=5):
    # 一张卡反推出所有接得住的订单，任何一单都不能漏。
    assert len(deck)==len(set(deck))
    hit=Counter()
    for w in deck:
        assert len(w)==n and set(w)<=set('0123')
        hit.update(product(*[[t for t in LIST if x in t]for x in w]))
    assert len(hit)==6**n
    return sum(v==1 for v in hit.values())

def menus(data):
    four,five=witness()
    offered(four,4);assert offered(five)==1860
    assert all(len(project(a,b))>=2 for a,b in product(LIST,repeat=2))
    assert project('03','13')=='13'and project('12','03')=='12'
    assert [list(map(int,r[:2]))for r in rows('nconstruct')]==[[0,6],[1,9],[2,10],[3,10]]
    assert [' '.join(r[2].split('、'))for r in rows('nconstruct')]==list(EXPAND)
    assert [p for p in product(range(21),repeat=4)if sum(p)==77 and tuple(sorted(p))==p and p[0]+p[2]>=38]==[(18,19,20,20),(19,19,19,20)]
    assert data['milli']==[8064,8190,11466,12978]
    assert [p['class']for p in data['prices']]==[1]*7+[10]*2
    for p in data['prices']:
        deck=p['deck'];assert len(deck)==85
        assert offered(deck)==(1860 if p['class']==1 else 1847)
        widths=[len({(w[i],w[j])for w in deck})for i,j in combinations(range(5),2)]
        assert sum(t<=12 for t in widths)==1 and min(widths)==(10 if p['class']==1 else 12)
        costs=[sum(data['milli'][int(x)]for x in w)for w in deck]
        assert max(costs)==p['peak']and sum(costs)==p['total']
    assert [tuple(int(v.replace('.',''))for v in r)for r in rows('ncost')]==[(58842,4217598,4217598),(58590,4250106,4245318),(58464,4250484,4245570)]
    assert [(p['peak'],p['total'])for p in data['prices'][-3:]]==[(58842,4217598),(58590,4245318),(58464,4245570)]
    assert 4250484-4245570==4914 and 4250106-4245318==4788 and 4245318-4217598==27720
    assert [r[-1]for r in rows('nroutes')]==['78 到 85','86','87','109','114']
    assert LOW>2**54 and LOW<=HIGH<2**55
    assert [int(r[1].replace(' ',''))for r in rows('ncode')]==[2**54,LOW,HIGH,2**55]
    assert all(sorted(Counter(min(t,key=o.index)for t in LIST).values())==[1,2,3]for o in permutations('0123'))
    assert 7**3<2**3*3**2*6==432
    assert 274**6<432*100**6<276**6
    old,new=(25627,10000),(256309246,100000000)
    both=[(bound(n,*old),bound(n,*new))for n in range(1,257)]
    assert all(a==b for a,b in both[:108])and both[108]==(148,149)
    assert both[39][1]==55 and (3**40-1).bit_length()==64
    assert '2.56309246' in str(KEYS['beyond'].blocks)
    print('第 301–319 页　两步展开 35、85 张，查完九份报价库各 7776 张订单，按整数比较 256 组下界。')

def compare(data):
    root=SRC.parents[1]
    def read(dir,fn='checks.json'):
        return json.loads((root/dir/'evidence'/fn).read_bytes())
    p=read('合流计数/逐位/三路上限/带数据')
    assert len(p['sv']['runs'])==48 and sum(t[-1]for t in p['sv']['runs'])==4850144
    assert len(p['sv']['mutations'])==4 and set(p['sv']['mutations'].values())=={'mismatch'}
    inp=p['binding']['inputs']
    assert len(inp)==30 and {(len(t['roles']['inputs']),t['roles']['bits'])for t in inp}==set(product(range(2,12),(1,2,8)))
    assert len(p['binding']['controls']['rejected'])==5
    for n,q,clear,t in p['binding']['cases']:
        b={'triple':3,'pair':2,'private':1}[t['kind']]
        assert (t['K'],t['R'])==term(n,b) and t['pre']==t['K']+(q-1)*t['R']
        assert t['total']-t['pre']==(1 if clear else q)
    idx=read('备选方案/三色')
    assert idx['bounds']==[78,85]and(idx['index']['base'],idx['index']['accepted'],idx['index']['counts'][-1])==(33003,56,816)
    assert idx['common']['pairs']==733 and not idx['common']['open']and min(map(int,idx['common']['misses']))==98
    table=read('备选方案/十二格','types.json')['prices']
    assert data['prices']==[dict(deck=t['deck'],peak=t['peak'],total=t['total'],**{'class':t['choices'][0][0]})for t in table]
    swap=read('备选方案/换路不变')
    assert [swap['all'][s][-1]['cost']for s in ['whole','equivariant','priority']]==[87,109,114]
    assert [swap['forty']['lower']['minimum'],swap['forty']['upper']['price']]==[LOW,HIGH]
    assert read('恢复边界')['integer']['first_change']==[109,148,149]
    print('与合流、三色、十二格、换路、恢复边界的已保存记录一致。')

def verify(check=False):
    assert [serial(k)for k in ('nstart','nthree','ndata','nconstruct','ncost','nxrate','ntest','nanswer','nnext','nreply','end')]==[277,285,292,301,307,313,315,316,317,318,320]
    data=json.loads(DATA.read_bytes())
    control();menus(data)
    if check:compare(data)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('请勿关闭断言')
    verify('--compare'in sys.argv)
