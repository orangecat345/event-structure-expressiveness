"""《分析事件结构》课堂复算。Python 3.10+ 标准库。请勿用 -O（会关闭断言）。
这里穷举的是小例子和写明的表。一般定理、任意合编的下界与工程条件另见资料索引。
"""
from fractions import Fraction as F
from itertools import product,permutations,combinations
from collections import Counter,defaultdict,deque
from math import comb,prod,factorial,ceil
from pathlib import Path
import json, sys
from catalog import PAGES,KEYS,ANSWERS,CHAPTERS,SRC
from checkpoint import CHECKS
from reader import LABS
from extract_results import C,V

def prefixes(*words):return {w[:i] for w in words for i in range(len(w)+1)}
def bag(H,h):return {w[len(h):] for w in H if w.startswith(h)}
def rowdata(k):
    blocks=[b for b in KEYS[k].blocks if b[0]=='tab']
    assert len(blocks)==1,(k,len(blocks))
    return blocks[0][2][1:]
def powerset(s):
    for k in range(len(s)+1):
        yield from map(frozenset,combinations(s,k))
def bits(k):return (k-1).bit_length()

def first():
    H=prefixes('ABC','BAC')
    assert H=={'','A','B','AB','BA','ABC','BAC'}
    assert len({frozenset(w) for w in H})==5
    assert {w for w in ('B','BC','CBA','AB','BAC') if w in H}=={'B','AB','BAC'}
    assert H-prefixes('ABC')=={'B','BA','BAC'}
    good={s for s in powerset('ABCDE') if (not (s&set('BC')) or 'A' in s) and
          not (set('BC')<=s) and ('D' not in s or 'B' in s)}
    assert {''.join(w) for w in permutations('RABC') if w[0]=='R' and w[-1]=='C'}=={'RABC','RBAC'}
    assert len(good)==10 and sum('E' in s for s in good)==5
    H2=prefixes('ABCDX','ABDCX','BACDY','BADCY')
    assert bag(H2,'AB')&bag(H2,'BA')=={'','C','D','CD','DC'}
    assert bag(H2,'AB')-bag(H2,'BA')=={'CDX','DCX'}
    assert bag(H,'AB')==bag(H,'BA')=={'','C'}
    lights=[''.join(w) for w in permutations('ABCD') if w.index('A')<w.index('B')]
    assert len(lights)==12 and len(set(map(frozenset,prefixes(*lights))))==12
    assert factorial(10)==3628800 and 2**10==1024
    print('01–04　饮水站有 7 段历史、5 张照片。贴纸台 10 张。四灯加上 A 早于 B 后有 12 条全程。')

def second():
    def coin(h):
        b=f=0
        for e in h:
            if e=='A' and not b:f=1
            if e=='B':b=1
        return f
    assert [coin(w) for w in ('AB','BA')]==[1,0]
    H=prefixes('ABC','BAC')
    def factors(test,observe,domain):
        rows=defaultdict(set)
        for h in domain: rows[observe(h)].add(test(h))
        return all(len(v)==1 for v in rows.values())
    h=H-{'ABC','BAC'}
    for obs,expected in [(len,[1,0,0]),(frozenset,[1,1,0]),(lambda w:(frozenset(w),coin(w)),[1,1,1])]:
        assert [factors(fn,obs,g) for fn,g in [(lambda w:len(w)==2,h),(lambda w:'A' in w,h),(lambda w:w[0],{'AB','BA'})]]==expected
    def clock(ys,policy):
        return {tuple(int(policy(x+y)) for y in ys) for x in (2,5,9)}
    assert clock((10,7,3),lambda s:s==12)=={(1,0,0),(0,1,0),(0,0,1)}
    assert clock((10,7,3),lambda s:s<=12)=={(1,1,1),(0,1,1),(0,0,1)}
    assert len(clock((8,),lambda s:s<=12))==2
    assert F(6,10)*F(2,6)+F(4,10)*F(3,4)==F(1,2)
    assert F(3,4) in {F(j,4) for j in range(5)} and F(1,3) not in {F(j,4) for j in range(5)}
    print('05–08　守护、观察者、计时答题表与抽签的分组结果相符。')

def check_updates():
    # 只在双方都未使用的动作上检查许可。更新只能在自己的读窗内区分历史。
    H=prefixes('b','dac','cab','cba')
    assert len(H)==10
    def conflicts(codes):
        decisions={}
        for w in H:
            for e in 'abcd':
                if e in w:continue
                obs=frozenset(w) if e in 'ab' else ('a' in w) if e=='d' else ()
                key=(codes[w],obs,e);ans=(w+e in H)
                if decisions.setdefault(key,ans)!=ans:return True
        return False
    def codes_from(f):
        codes={'':0}
        for w in sorted(H-{''},key=len):
            codes[w]=f(codes[w[:-1]],w[-1],w[:-1])
        return codes
    # 固定初始码为 0 不失一般性。两种码 × 四个按钮，共 8 个二选一表项。
    witnesses=[]
    for tab in product((0,1),repeat=8):
        r=codes_from(lambda q,e,_:tab[2*'abcd'.index(e)+q])
        if not conflicts(r):
            assert [r['cab'],r['cba']]==[1,0]
            witnesses.append(tab)
    assert {i for i,a in enumerate(zip(*witnesses)) if len(set(a))==2}=={0,5,7}
    assert len(witnesses)==8 and conflicts({w:0 for w in H})
    u=[lambda q,e,w:int(e!='a'),
       lambda q,e,w:int(q==2) if e=='a' else (2 if e=='b' and q==1 else 1),
       lambda q,e,w:0 if e=='a' or (e=='b' and 'a' in w) else 1]
    used=[codes_from(f) for f in u]
    for r in used:assert not conflicts(r)
    prices=[(len(set(r.values())),len({r['cab'],r['cba']})) for r in used]
    assert prices==[(2,2),(3,1),(2,1)]
    for (w,enabled,*nums) in rowdata('threeX'):
        w='' if w=='空白' else w
        assert enabled.replace(' ','').replace('无','')==''.join(e for e in 'abcd' if w+e in H)
        assert list(map(int,nums))==[r[w] for r in used]
    # 发水前的四张照片。全照片更新只需 2 码，盲换时所有两码表都失败。
    def enough(tab):
        z={'':0}
        for w in ['A','B','AB','BA']:z[w]=tab[2*'AB'.index(w[-1])+z[w[:-1]]]
        return {z[w] for w in ('','A','B')}.isdisjoint({z['AB'],z['BA']})
    assert not any(enough(t) for t in product(range(2),repeat=4))
    # 逐桌拼表是上界。这里不据此排除其他混写。
    assert [(3**i*2**(3-i),2**(3-i)) for i in range(4)]==[(8,8),(12,4),(18,2),(27,1)]
    for r in range(4):
        assert 2**(3-r)==prod((1 if j<r else 2) for j in range(3))
    print('09–12　穷举了 X 的 256 张盲换两码表，其中',len(witnesses),'张许可完全正确，全部被迫分开。核对三份的四个拼法。')

def cycle():
    near=lambda a,b:(a-b)%5 in (1,4)
    def coloring(t):return all(x!=y for x,y in zip(t,t[1:]+t[:1]))
    assert not any(coloring(x) for x in product(range(2),repeat=5))
    assert coloring([0,1,0,1,2])
    # 两份五环的 8 张牌和首次出现规则。
    cards=[('13','13'),('13','24'),('24','13'),('24','24'),('35','35'),('35','41'),('41','35'),('52','52')]
    board={}
    for k,(rs,cs) in enumerate(cards,1):
        for r,c in product(rs,cs):board.setdefault((int(r),int(c)),k)
    assert len(board)==25 and [board[5,i] for i in range(1,6)]==[6,8,5,6,5]
    for ((a,b),i),((c,d),j) in combinations(board.items(),2):
        if near(a,c) or near(b,d):assert i!=j
    alpha=max(len(s) for s in powerset(range(5)) if not any(near(a,b) for a,b in combinations(s,2)))
    assert alpha==2 and 7*alpha<5*3
    for n in range(1,6):
        p=F(2,5)**n;r=1/p;t=ceil(r)
        assert (1-p)**t<=F(1,2) and 5**n*(1-p)**(3*n*t)<1
    print('10、14　核对五环涂色和两环的 25 个格子。按行计票排除七色。')

def tensor():
    # 一项是 (时间, 灯)。逐项比较分布，不依赖随机抽样。
    all3=list(product(range(2),repeat=3))
    ind={tuple(zip(t,l)):F(1,64) for t,l in product(all3,repeat=2)}
    broad={tuple((x,x^z) for x in t):F(1,16) for t,z in product(all3,range(2))}
    assert len(broad)==16 and len(ind)==64
    def prob(dist,pred):return sum(q for v,q in dist.items() if pred(v))
    together=lambda rec:len({x^y for x,y in rec})==1
    for w,ans in [(0,F(1,4)),(F(1,2),F(5,8)),(F(1,4),F(7,16)),(F(3,4),F(13,16)),(1,1)]:
        mix={k:(1-w)*p+w*broad.get(k,0) for k,p in ind.items()}
        assert prob(mix,together)==ans and sum(mix.values())==1
        assert sum(q>0 for q in mix.values())==(16 if w==1 else 64)
        for i in range(3):
            for card in product(range(2),repeat=2):
                assert prob(mix,lambda rec:rec[i]==card)==F(1,4)
        for j in range(2):
            for v in all3:
                assert prob(mix,lambda rec:tuple(p[j] for p in rec)==v)==F(1,8)
    # 代数收缩，甲只在两线相等时给权重。
    table={(a,b,c):sum(F(1,2) for x,y in product(range(2),repeat=2)
           if x==y==a and x==b and y==c) for a,b,c in all3}
    assert [table[k] for k in all3]==[F(1,2)]+[0]*6+[F(1,2)]
    print('13　以分数重算 64 种记录、五种混合比例、单站边缘和两线代数表。')

def roots():
    H=prefixes('b','dac','cab','cba')
    t={r[0][2]:list(map(int,r[1:])) for r in rowdata('roots')}
    assert set(t)==set('abcd')
    def walk(w,q):
        for x in w:q=t[x][q]
        return q
    for h in H:
        assert walk(h,0)!=walk(h,1)
        for root in range(2):
            j=walk(h,root)
            guards={'a':'c' in h or 'd' in h,'b':'d' not in h,'c':j in (0,1,4),'d':'a' not in h and j in (0,1)}
            for e in set('abcd')-set(h):
                assert guards[e]==(h+e in H),(root,h,e,j)
    assert all(walk('cab',q)==walk('cba',q) for q in range(2))
    assert [walk('dac',q) for q in range(2)]==[2,3]
    for k in range(1,21):assert 5*(k//2)+3*(k%2)==ceil(F(5,2)*k)
    print('15　用正文的五码表逐格检查两种起点、十段历史、所有新鲜按钮和严格会合。')

def flips():
    # 用 2×3 的全部 64 张表验证四角判据。
    for a in product(range(2),repeat=6):
        corners=all(a[i]^a[j]^a[i+3]^a[j+3]==0 for i,j in combinations(range(3),2))
        can=any(all((a[3*i+j]^s[i]^s[2+j])==0 for i,j in product(range(2),range(3))) for s in product(range(2),repeat=5))
        assert can==corners
    ms=[76,53,211];windows=[{1,2,3}]*2+[{1,2}]*2+[{1,3}]*2+[{2,3}]*2
    def denied(mask):return set().union(*(win for j,win in enumerate(windows) if mask>>j&1))
    assert all(denied(m)=={1,2,3} for m in ms)
    assert denied(76-64)=={1,2} and denied(211-64)=={1,2,3} and 53&64==0 and 53^4^8==57
    ring=[(i,(i+1)%6) for i in range(6)]
    for switches in product((0,1),repeat=6):
        assert sum((i==5)^switches[a]^switches[b] for i,(a,b) in enumerate(ring))%2==1
    for j in range(6):
        assert any(not any((i==5)^switch[a]^switch[b] for i,(a,b) in enumerate(ring) if i!=j) for switch in product((0,1),repeat=6))
    assert 50**3==125000 and 52**3==140608 and 134056-2**17==2984 and 2**17-130832==240
    print('16　查完二行三列表，复算分叉编号、归还 c0 的许可和十七位预算差额。')


def projection():
    def may(w):return 'c' in w or w.rfind('a')<=w.rfind('d')
    assert [may(s) for s in ('ad','da','cad','cda')]==[1,0,1,1]
    # 饮水站的两个顺序参与者。按固定字母表同步，单次动作不重复。
    H=prefixes('ABC','BAC')
    def proj(w,part):return ''.join(c for c in w if c in part)
    def accepts(w):return 'AC'.startswith(proj(w,'AC')) and 'BC'.startswith(proj(w,'BC'))
    for k in range(5):
        for letters in product('ABC',repeat=k):
            w=''.join(letters)
            assert accepts(w)==(w in H)
    # 枚举能保持 A、B 独立的参与名单，检查第一次违法以及覆盖。
    names=[t for t in powerset('ABC') if t and not {'A','B'}<=t]
    rejects={w+e for w in H for e in 'ABC' if w+e not in H}
    def fits(parts):
        return set().union(*parts)==set('ABC') and all(
          any(proj(w,p) not in {proj(v,p) for v in H} for p in parts) for w in rejects)
    assert min(sum(map(len,g)) for g in powerset(names) if fits(g))==4
    assert all(len(proj('ABC',s))<=1 for s in ['A','B','C'])
    print('17、18　按序增删依赖，检查两本小册子的投影，最小参与关系数为 4。')

def fifo():
    rows=rowdata('recover')
    edges=[[(int(r[0]),int(r[j])) for r in rows if r[j]!='无'] for j in range(1,4)]
    valid=[x for x in product(range(2),repeat=4) if not x[0] and any(x) and
        all(len({x[j]-x[i] for i,j in col})==1 for col in edges)]
    assert set(valid)=={(0,1,0,1),(0,0,1,1)}
    phase=lambda p,q,r:(p^q,q^r)
    visits=set();todo=deque([(0,0,0)]);checked=0
    while todo:
        s=todo.popleft()
        if s in visits:continue
        visits.add(s)
        w,o=phase(*s);name='EOWD'[2*w+o];idx='EWOD'.index(name)
        for op in range(3):
            legal=[not w,w and not o,o][op]
            assert bool(legal)==(idx in dict(edges[op]))
            if legal:
                x=list(s);x[op]^=1;w1,o1=phase(*x)
                assert 'EOWD'[2*w1+o1]=='EWOD'[dict(edges[op])[idx]]
                checked+=1;todo.append(tuple(x))
    assert len(visits)==8 and checked==10
    for b in [1,3,7]:
        m=2**b
        assert bits(2*m+1)==b+2
        # 对 p,q,r 加一字，任意两个合法的连续数据都能提前登记后转交。
        for x,y in product(range(m),repeat=2):
            p=q=r=0;up=None;slot=None
            for action,value in [('T',x),('F',None),('T',y),('B',None),('F',None),('B',None)]:
                w,o=phase(p,q,r)
                assert w==int(up is not None) and o==int(slot is not None)
                if action=='T': assert not w;up=value;p^=1
                elif action=='F':assert w and not o;slot=up;up=None;q^=1
                else:assert slot==(x if not r else y);slot=None;r^=1
            assert p==q==r==0 and up is slot is None
    print('19、20　从四行匿名表找回两种非零黑白贴法。查完八种相位和 1、3、7 位的所有相邻字对。')

def join():
    for lanes,states,required in [('IJ',5,3),('ABC',9,4)]:
        permits={frozenset(set(lanes)-taken) if len(taken)<len(lanes) else frozenset('F')
                 for taken in powerset(lanes)}
        permits.add(frozenset('R'))
        assert len(permits)==states and bits(len(permits))==required
    z=0;vals=[];andval=[]
    for xy in ['01','11','10','00','10','11']:
        z=int(xy[0]) if xy[0]==xy[1] else z
        vals.append(z);andval.append(int(xy=='11'))
    assert vals==[0,1,1,0,0,1] and andval==[0,1,0,0,0,1]
    def strict(u):q,r,d,e=u;return (q&r)&(d|e)
    def cross(u):q,r,d,e=u;return (q&e)|(r&d)
    stable=[u for u in product(range(2),repeat=4) if u[0]>=u[2] and u[1]>=u[3]]
    assert len(stable)==9 and all(strict(u)==cross(u) for u in stable)
    assert (strict((0,1,1,0)),cross((0,1,1,0)))==(0,1)
    for i in range(4):
        assert any(strict(x)!=strict(y) and x[:i]+x[i+1:]==y[:i]+y[i+1:] for x,y in combinations(stable,2))
    # 时间全取整数。在每个单位区间的左端求值，逐段统计上升沿。
    def spans(width,delay,skew):
        high=False;out=[]
        for t in range(delay+skew+width+1):
            x=bool(t>=skew and (delay<=t<delay+width or delay+skew<=t<delay+skew+width))
            if x and not high:out.append([t])
            if high and not x:out[-1].append(t)
            high=x
        return out
    count=0
    for w,d,s in product(range(1,9),range(11),range(19)):
        assert len(spans(w,d,s))==1+int(w<s<d+w)
        assert spans(w,0,s)==[[s,s+w]]
        count+=1
    assert spans(2,6,3)==[[6,8],[9,11]] and spans(3,5,4)==[[5,8],[9,12]]
    assert (max(2,5,4)+1+2,max(2,5,4)+1+2+3+1)==(8,12)
    print('21–23 和结业挑战　五种与九种许可、稳定九格、C 元件、',count,'组整数脉冲和 8、12 ns 时间界相符。')

def measurements():
    data=json.loads((SRC/'随书数据.json').read_text('utf8'))
    assert len(data['原件指纹'])==7
    survey=data['普查面积升序']
    assert len(survey)==283 and survey[0]==7.308<survey[1]
    def total(S,k):return sum(r[k] for r in S.values())
    labels=['原件','相位 C','最小面积','严格式加缓冲','交叉项','保留 6U 整形']
    rows=rowdata('results');trial=[]
    for name,note,row in zip(V,labels,rows,strict=True):
        single=data['四角单组'][name];batch=data['连续流'][name];early=data['提前重入'][name]
        assert list(single)==list(batch)==list(early)==C
        assert all(r['n']==1536 for r in single.values())
        assert total(single,'n')==6144 and total(batch,'batches')==108
        assert all(r['batches']==27 and r['offered']==27*64 for r in batch.values())
        assert total(early,'rows')==5256
        if name=='phase':assert total(early,'fail')==0
        if name not in ('phase','raw'):assert total(early,'negative_bad')>0
        area=data['独立核心面积'][name]
        delay=max(r['to_fire'][-1] for r in single.values())
        margin=min(r['margin'] for r in single.values())
        stats=[note,f'{area:.3f}',str(total(single,'bad')),str(total(batch,'failures')),
               '不排名' if name=='raw' else str(delay),str(margin)]
        assert [s.replace(' ','').replace('−','-') for s in row]==[s.replace(' ','') for s in stats],(name,row,stats)
        if name=='raw':
            assert [total(single,k) for k in ('bad','multi','take_twice','clean_duplicate')]==[170,170,114,104]
            assert total(batch,'timeouts')==45
        else:
            assert not total(single,'bad') and not total(batch,'failures')
            trial.append((area,delay,margin,name))
    def choose(minimum):
        return min((a,n) for a,t,m,n in trial if t<=500 and m>=minimum and a<=9)[1]
    assert (choose(40),choose(20))==('set0d0','aset3d0')
    raw=data['慢冷角错开500']['raw']
    assert raw['req0']==[[-500,-208]] and raw['req1']==[[0,292]]
    assert raw['notify']==[[244,403],[606,904]] and raw['returned'][0]==[951,1238]
    assert [z[0] for z in raw['take']]==[495,61254] and raw['ack'][0][0]==61016
    assert [z[0] for z in raw['outgoing']]==[1229,61988] and raw['take'][1][0]-raw['take'][0][0]==60759
    assert data['慢冷角错开500']['aset0d0']['notify']==[[218,404]]
    assert [z[0] for z in data['慢冷角错开500']['aset0d0']['take']]==[470]
    for name,expected in [('aset0d0',13),('set0d0',44)]:
        x=data['快热角脉宽'][name]
        bound=x['W']-max(x['ck_rise'])+min(x['oa_fall'])-max(x['oa_rise'])+x['buf'][1]-x['buf'][0]
        assert x['min_width_bound']==bound
        assert bound-x['ck_limit']==x['margin_bound']==x['measured_margin']==expected
    z=data['加缓冲版有限模型']
    assert z['ok'] and (z['abstract_states'],z['pairs'],z['edges'],z['silent_cycle'])==(13,85,144,False)
    assert len(z['mutations'])==4 and not any(z['mutations'].values())
    print('23、24　重新合计 6 个候选各 4 角，逐格比对课本。原件 170 组失败，104 组完整双取链。余量 13/44 ps。')

def main():
    if not __debug__:raise RuntimeError('不要用 -O 关闭断言')
    assert len(PAGES)==320 and len(CHECKS)==len(CHAPTERS)==len(LABS)==24
    assert sum(len(v) for v in ANSWERS.values())==72
    for i,((dest,_,opt),(key,t)) in enumerate(zip(CHECKS,LABS),1):
        assert KEYS[dest].lesson==i==KEYS[key].lesson,(i,key)
        assert len(opt)==3 and sum(o[0] for o in opt)==1
    for f in (first,second,check_updates,cycle,tensor,roots,flips,projection,fifo,join,measurements):f()
    from verify_supplement import verify
    verify()
    from verify_timecase import verify as timing
    timing()
    from verify_exchange import verify as exchange
    exchange()
    from verify_part import verify as part
    part()
    print('课堂复算通过。范围与未覆盖的证明详见《资料索引》。')
if __name__=='__main__':main()
