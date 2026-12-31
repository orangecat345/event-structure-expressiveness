"""《研究补课》独立复算。本文件可在解压后的书稿目录内只用标准库运行。"""
from itertools import combinations, product, permutations
from pathlib import Path
from collections import Counter,defaultdict
from math import prod, factorial
import json
from catalog import KEYS,PAGES,SRC,serial

def lines(p):
    (data,)=[b[-1]for b in KEYS[p].blocks if b[0]=='tab']
    return data[1:]

def price(k):
    a,b,c=sorted(2*v for v in k)
    std=(50+a)*(50+b)*(50+c)
    P=(52+c)*((50+a)*(50+b)+16)
    S=std+6079+39*(a+b+c)
    R=std+(50+a)*(50+b)+3425+13*(a+b)+39*c
    return [P,R,S],[(52+a)*(52+b)*(52+c),(52+c)*((50+a)*(50+b)+78),
             min(P,R,S),std+1196,std+692,std+418,std+96,std]

def axes():
    T=lines('jtable')
    assert [a[0]for a in T]==['空','b','d','c','da','ca','cb','F']
    T=[[int(v)for v in row[1:]]for row in T]
    assert {i for row in T for i in row}==set(range(17))
    edges=({'b':1,'d':2,'c':3},{},{'a':4},{'a':5,'b':6},{},{'b':7},{'a':7},{})
    Q=({'c':1,'d':1},{'c':0,'d':0},{'c':0},{'d':0},{'c':1},{},{'d':0},{})
    updates={};out={}
    for i,j in product(range(8),repeat=2):
        c=T[i][j]
        for a,h in enumerate((i,j)):
            for k,v in edges[h].items():
                ct=T[v][j] if a==0 else T[i][v]
                assert updates.setdefault((c,a,k),ct)==ct
            for k,u in Q[h].items():
                assert out.setdefault((c,a,k),u)==u
    def go(s):
        d=[0]
        for x in s.split():
            d.append(updates[d[-1],int(x[0]),x[1]])
        return d
    assert [go(u)for u in ['0d 1c 1b','1c 0d 1b','1c 1b 0d']]==[[0,5,6,7],[0,1,6,7],[0,1,3,7]]
    assert go('1c 0c 0b 1a')==[0,1,6,12,13]and go('1c 1a 0c 0b')==[0,1,2,7,13]
    def classify(row):
        # Two independent copies. Identify roots and propagate deterministic updates.
        def bad(i,j):
            parent=list(range(34))
            def rep(x):
                while x!=parent[x]:x=parent[x]
                return x
            queue=[(i,17+j)]
            while queue:
                u,v=map(rep,queue.pop())
                if u==v:continue
                parent[u]=v
                f={};g={}
                for off,t in product((0,17),range(8)):
                    z=rep(row[t]+off)
                    for key,value in Q[t].items():
                        if g.setdefault((z,key),value)!=value:return True
                    for key,b in edges[t].items():
                        w=row[b]+off
                        queue.append((f.setdefault((z,key),w),w))
            return False
        s=set(row)
        pairs={tuple(sorted((a,b)))for a,b in combinations(s,2)if bad(a,b)}
        maxset=max(k for k in range(len(s)+1)if any(all(p in pairs for p in combinations(U,2))for U in combinations(sorted(s),k)))
        return pairs,maxset
    assert classify(T[0])==({(0,3),(0,1),(1,2)},2)
    assert classify(T[2])==({(5,6),(5,7),(6,7)},3)
    assert classify([row[2]for row in T])[1]==2
    R=[2**i*3**(5-i)for i in range(6)]
    assert R==list(map(int,lines('jwire')[0][1:]))
    assert [(v-1).bit_length()for v in R]==list(map(int,lines('jwire')[1][1:]))
    assert 3**5==243==84+78+81
    print('第 200–204 页　64 格，守护、换码、分离图、五份读线表。')
def prices():
    convert=lambda t:int(t.replace(' ',''))
    for s,*v in lines('jlight'):
        assert price(map(int,s))[0]==list(map(convert,v))
    p=price([0,0,0])[1]
    I=[1,2,2,4,5,6,3,1]
    assert [[w,p[w-1],I[w-1],52**(3-j)*50**j]for w in range(1,9)for j in [w.bit_length()-1]]==[list(map(convert,v))for v in lines('jlogs')]
    assert 2**17-p[2]==240 and 2**17-241>=130000 and p[1]-2**17==2984
    assert price([0,0,1])[1][3]>2**17>=price([0,0,1])[1][4]
    counts=Counter()
    for J in product(range(8),repeat=3):
        candidates,L=price(j.bit_count()for j in J)
        assert all(x>y for x,y in zip(L,L[1:]))
        assert candidates.count(min(candidates))==1
        counts['PRS'[candidates.index(min(candidates))]]+=1
    assert counts=={'P':331,'R':108,'S':73}
    A,B,C=[set(map(convert,r[1].split(' 或 ')))for r in lines('jbad')]
    assert A&B and B&C and not A&C
    print('第 205、207、209 页　三种分工、预算及空交集。',dict(counts))

def machines():
    d=json.loads((SRC/'研究实验.json').read_text('utf8'))
    assert set(d)=={'3','5'}
    for name,v in d.items():
        ts=v['tapes'];w=tuple(map(len,ts))
        assert (name,w)in [('3',(0,8,8)),('5',(20,20,20))]
        if name=='3':
            assert ts[1]==ts[2]==[8,9,10,11,1,6,7,3]
        else:
            assert ts[0]==ts[1]==ts[2]==[int(t)for r in lines('jtapes')for t in r[1].split('、')]
        start=((0,0,0),v['start'])
        counts={start:1};states=[];arcs={};edges=0;used=set()
        for k in range(sum(w)+1):
            nexts=defaultdict(int)
            for h,n in counts.items():
                states.append(h);z,c=h
                g=arcs[h]={}
                for i,t in enumerate(ts):
                    if z[i]==len(t):continue
                    y=list(z);y[i]+=1
                    key=str(t[z[i]])
                    x=v['transitions'][str(c)][i][key]
                    used.add((str(c),i,key))
                    g[i]=(tuple(y),x)
                    nexts[g[i]]+=n
                    edges+=1
            if not nexts:break
            counts=nexts
        assert used=={(c,i,k)for c,g in v['transitions'].items()for i,d0 in enumerate(g)for k in (d0 or {})}
        final={s:t for (z,s),t in counts.items()}
        assert final=={a:int(b)for a,b in v['totals']}
        total=sum(final.values())
        assert total==factorial(sum(w))//prod(factorial(i)for i in w)
        # Backward equivalence by identical continuations.
        colors=defaultdict(dict);tag={};instant=set();needed=set()
        for h in reversed(states):
            z,c=h;g=arcs[h];row=colors[z]
            key=tuple(tag[g[i]]for i in g)if g else c
            tag[h]=row.setdefault(key,len(row))
            for i,j in combinations(g,2):
                a,b=arcs[g[i]][j],arcs[g[j]][i]
                slot=(i,z[i]+1,j,z[j]+1)
                if a!=b:instant.add(slot)
                if tag[a]!=tag[b]:needed.add(slot)
        def run(order):
            h=start
            for i in order:h=arcs[h][i]
            return h[1]
        if name=='3':
            base=[1]*4+[2]*6+[1]*2
            assert run(base)==1750
            for u,z,c in [([1,2],1698,1471),([2,1],1697,979)]:
                assert run(base+u)==z and run(base+u+[1,2])==c
            assert final=={979:6435,1471:6435} and total==12870
            assert instant==needed=={(1,7,2,7)}
            assert (len(colors),len(states),edges)==(81,85,148)
        else:
            # Track all ordered-window containments and compare every final code.
            allowed={(min(i,j),a if i<j else b,max(i,j),b if i<j else a)
                for i,j in permutations(range(3),2)for a,b in [(19,7),(20,9)]}
            assert allowed==needed
            table=defaultdict(set)
            table[start].add(frozenset())
            seen=set()
            for h in states:
                z,c=h
                for flags in table.pop(h):
                    if not arcs[h]:
                        wino=[i for i in range(3)if sum(x==i for x,y in flags)==2]
                        assert len(wino)<=1
                        target=53695 if not wino else 71788 if len(flags)==3 else [71399,54049,53702][wino[0]]
                        assert target==c
                        seen.add(flags)
                    for i,g in arcs[h].items():
                        draw=set(flags)
                        if z[i]==18:
                            draw.update((i,j)for j in range(3)if j!=i and z[j] in (7,8))
                        if z[i]==8:
                            draw.difference_update((j,i)for j in range(3)if z[j]==19)
                        table[g].add(frozenset(draw))
            assert not table and len(seen)==25
            pub=[0]*4+[1]*4+[2]*4
            def route(i=-1,last=False):
                ab=[j for j in range(3)if i!=j]
                order=pub.copy()
                if i<0:order.extend(j for j in ab for _ in range(12))
                else:
                    order.extend([i]*12+[ab[0]]*4+[ab[1]]*4+[i]*4)
                    if not last:order.extend(j for j in ab for _ in range(8))
                order.extend(j for j in ab for _ in range(12 if last else 4))
                assert all(order.count(i)==20 for i in range(3))
                return run(order)
            assert [route(),route(0),route(1),route(2),route(0,True)]==[53695,71399,54049,53702,71788]
            assert min(final,key=final.get)==71788 and 524e9<total/final[71788]<525e9
            assert round(100*final[53695]/total,5)==99.99988 and len(str(total))==27
            assert len(instant)==21 and len(needed)==12 and len(final)==5
            assert (len(colors),len(states),edges)==(9261,10045,27999)
        print('纸带',name,'状态',len(states),'边',edges,'穿插',total,'关键比较',len(needed))
def games():
    # Exhaust every binary terminal assignment on the three example histories.
    words=['ABC','ACB','CAB']
    def bits(t):return (t.index('A')<t.index('C'),t.index('B')<t.index('C'))
    for f in product(range(2),repeat=3):
        pairs=[i for i in range(2)if f[1]!=f[2*i]]
        assert all(f[i]==f[j] or any(bits(words[i])[1-k]!=bits(words[j])[1-k]for k in pairs)for i,j in combinations(range(3),2))
    assert 2*4+2*3+1*4==18 and 3*3+2*3+3*2==21
    t=json.loads((SRC/'时差数据.json').read_text('utf8'))
    assert len(t)==4
    freq=Counter()
    for case,labs in t.items():
        assert set(labs)=={'raw','aset0d0','set0d0'}
        for k,rows in labs.items():
            assert len(rows)==321
            for j,r in enumerate(rows):
                assert r[1] == -4000+25*j-int(case=='ssg_v0p81_125c'and k=='set0d0')
                assert r[-1] in ('?','1','2')
                if k!='raw':assert r[-1]=='1'
                else:freq[r[-1]]+=1
    assert freq=={'1':1244,'2':24,'?':16}
    rows=t['ssg_v0p81_-40c']['raw']
    for j,s in enumerate([375,500,600]):
        n,sk,w0,w1,l,d,l2,d2,y,z,ok=rows[160+s//25]
        assert n in (703,723,739)and w0==w1==292 and sk==s>w0 and y==z==int(ok)
        data='，'.join(str(x)+' 到 '+str(x+u)for x,u in [(l,d),(l2,d2)]if x>=0)
        assert lines('jtime')[j]==[f'{s} ps',f'−{s} 到 −{s-w0}',data,f'{y} 次']
    print('第 210–219 页　两种问法，实测扫点',dict(freq),'另核两位方案的两种驱动。')
def verify():
    assert serial('jtable')==200 and serial('jlogs')==205 and serial('jtest')==218 and serial('vspace')==220 and serial('mslip')==245 and serial('end')==len(PAGES)==320
    axes();prices();machines();games()
    from audit7 import audit
    checks=audit(SRC/'seven.json.xz')
    assert lines('jrare')[-1][-1]=='7'
    print('七问策略与六问排除',[(k,r['compressed_words'],r['lower_nodes'])for k,r in checks.items()])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('请勿关闭断言')
    verify()
