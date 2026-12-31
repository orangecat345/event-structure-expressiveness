"""Check symmetry, accounting, and three deterministic selection contracts.
Use --list to see the available five-way choices from the signed-off file.
"""
from swaps import *
import swaps, slices, sys, json, argparse
sys.path.insert(0,str(BASE.parent))
import library as L
F=E/'menus.json'
PRE=(8064,8190,11466,12978)
CASES=[('whole',False,[3,7,15,35,87]),('equivariant',True,[3,7,18,41,109]),
       ('priority','priority',[3,7,18,41,114])]
def put(x):
    return (json.dumps(json.loads(json.dumps(x)),sort_keys=True,ensure_ascii=False,indent=1)+'\n').encode('utf8')
def rowcheck(words):
    bank=set(words)
    need(len(bank)==len(words))
    hist=Counter();priv=Counter()
    n=len(words[0])
    for d in product(pairs,repeat=n):
        ans=[w for t in product(*d)if (w:=''.join(t))in bank]
        need(ans,'uncovered',d)
        if len(ans)==1:priv[ans[0]]+=1
        hist[len(ans)]+=1
    need(sum(k*v for k,v in hist.items())==len(words)*3**n)
    return dict(cases=sum(hist.values()),single=min(priv[w]for w in words),hist=sorted(hist.items()))
def choose(d,bank,flag):
    if flag=='priority':
        for p in permutations(letters):
            w=''.join(next(x for x in p if x in q)for q in d)
            if w in bank:return w,''.join(p)
        return None,None
    if flag=='equivariant':
        opts=sorted(set(d))
        for z in product(*opts):
            tab=dict(zip(opts,z))
            w=''.join(tab[q]for q in d)
            if w in bank:return w,tab
        return None,None
    for z in product(*d):
        w=''.join(z)
        if w in bank:return w,None
    return None,None
def passes(forms,flag):
    bank=set(expand(forms))
    n=len(forms[0])
    for d in combinations_with_replacement(pairs,n):
        w,v=choose(d,bank,flag)
        if w is None:return d
        need(all(x in p for x,p in zip(w,d)))
        if flag in ('priority','equivariant'):
            need(all(w[i]==w[j]for i,j in combinations(range(n),2)if d[i]==d[j]))
    return None
def check_all(quick=False):
    res={}
    for name,flag,target in CASES:
        data=[];ds=None
        for n,u in enumerate(target,1):
            if quick and n==5:continue
            ds,h=allsets(n,u,equivariant=flag)
            need(ds and all(sum(map(multiplicity,v))==u for v in ds))
            reps=sorted(set(map(canon,ds)))
            need(set(ds)==set().union(*(orbit(r)for r in reps)))
            for rep in reps:need(not passes(rep,name))
            data.append(dict(n=n,cost=u,count=len(ds),classes=len(reps),reps=reps,tally=h))
        res[name]=data
    return res
def relabel(found):
    reps={}
    all_labelled=set()
    for q in found:
        t=slices.structure(q)
        c={tuple(sorted(change(s,p)for s in t))for p in permutations(letters)}
        first=min(c)
        reps[first]=len(c)
        for s in c:
            for a in permutations(s):all_labelled.add(a)
    return sorted(reps.items()),sorted(all_labelled)
def prices(w):return sum(PRE[int(x)]for x in w)
def amount(x):return f'{x//1000}.{x%1000:03d}'
def frontier(banks):
    # Distinct labelled libraries. Keep a concrete representative at each
    # undominated pair (largest individual area, sum of areas).
    hist=Counter();wit={};seen=set()
    for form in banks:
        words=tuple(sorted(form));need(words not in seen)
        seen.add(words);p=list(map(prices,words))
        key=max(p),sum(p)
        hist[key]+=1;wit.setdefault(key,words)
    ans=[];best=None
    for a,b in sorted(hist):
        if best is None or b<best:
            ans.append(dict(peak=amount(a),total=amount(b),designs=hist[a,b],plans=wit[a,b]))
            best=b
    return dict(count=len(seen),frontier=ans)
def raw(layer):
    return [w+str(i)for i,s in enumerate(layer)for w in expand(s)]
def layer_test():
    with slices.tempfile.TemporaryDirectory()as tmp:
        g=slices.compile_cpp(tmp)
        fail,a=slices.run(g,85)
        good,b=slices.run(g,86)
    need(not fail and len(good)==4 and all(n==86 for n,q in good))
    return dict(below=a,at=b,masks=[q for _,q in good])
def bank(res,layers):
    need(tuple(L.PRICE[i]*1000 for i in L.TABLE)==PRE and set(L.six())==set(pairs))
    reports={}
    for name,flag,t in CASES:
        d=res[name][-1]
        forms=set().union(*(orbit(r)for r in d['reps']))
        need(len(forms)==d['count'])
        if name=='whole':need(seed in forms)
        reports[name]=dict(areas=frontier(expand(s)for s in sorted(forms)),
                representatives=[dict(forms=r,coverage=swaps.direct(r),
                            breaks=passes(r,{'whole':'equivariant','equivariant':'priority','priority':'priority'}[name]))
                    for r in d['reps']])
    reps,all_labelled=relabel(layers['masks'])
    reports['four']=dict(areas=frontier(raw(s)for s in all_labelled),
             representatives=[dict(forms=r,orbit=n,coverage=rowcheck(raw(r)))for r,n in reps])
    for name,value in reports.items():
        for p in value['areas']['frontier']:
            need(len(p['plans'])=={'four':86,**{k:v[-1]for k,_,v in CASES}}[name])
            rowcheck(p['plans'])
    return dict(pairs=L.six(),columns=L.TABLE,milli=PRE,offers=reports)
def audit_catalogue():
    a=json.loads(F.read_bytes())
    need(tuple(a['milli'])==PRE and tuple(a['columns'])==L.TABLE and put(a['pairs'])==put(L.six()))
    for name,d in a['offers'].items():
        for p in d['areas']['frontier']:
            words=p['plans']
            need(len(set(words))==len(words) and amount(sum(map(prices,words)))==p['total']
                 and amount(max(map(prices,words)))==p['peak'])
            # Closure under adjacent generators. All its consequences follow.
            k=4 if name=='four'else 5
            bag=set(words)
            need(all(w[:i]+w[i+1]+w[i]+w[i+2:] in bag for w in bag for i in range(k-1)))
            if k==5:
                forms=tuple(sorted(set(map(ordered,words))))
                need(not passes(forms,name))
            else:rowcheck(words)
    return sha256(F.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--list',action='store_true')
    p.add_argument('--kind',default='whole',choices=['whole','equivariant','priority','four'])
    p.add_argument('--point',default=1,type=int)
    p.add_argument('order',nargs='*')
    a=p.parse_args()
    menus=json.loads(F.read_bytes())['offers']
    if a.list or not a.order:
        for name,d in menus.items():
            print(name,d['areas']['count'])
            for i,r in enumerate(d['areas']['frontier'],1):
                print(i,r['peak'],r['total'],r['designs'])
        return
    need(len(a.order)==5 and all(k in pairs for k in a.order),'5 pairs from 01 02 03 12 13 23')
    options=menus[a.kind]['areas']['frontier']
    need(1<=a.point<=len(options))
    words=options[a.point-1]['plans']
    word,x=choose(a.order,set(words),a.kind)
    need(word is not None)
    print(word,amount(prices(word)),[L.TABLE[int(z)]for z in word],x)
if __name__=='__main__':main()
