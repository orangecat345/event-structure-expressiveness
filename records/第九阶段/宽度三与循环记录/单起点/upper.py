"""Check strict X and Y controllers before and after giving b an a-wire.

The small products are computed compositionally. For each mixture, also
recover the reachable image by scanning *all* tuples of original prefixes.
"""
from itertools import product
from sources import demand
XX=('b','dac','cab','cba')
YY=('abc','acb','bca')
def prefixes(long):
    return sorted({s[:i]for s in long for i in range(len(s)+1)})
X,Y=prefixes(XX),prefixes(YY)
mask={'a':'bc','b':'d','c':'','d':'a'}
IMAGE={'a':'c','b':'b','c':'a','d':'b'}
def pi(h):
    return ''.join(IMAGE[l]for l in h)

def project():
    demand(set(map(pi,X))==set(Y))
    demand(pi('cab')=='acb' and pi('cba')=='abc')
    ab={}
    for h in X:
        y=pi(h)
        for a in 'abcd':
            if a in h:continue
            yes=h+a in X
            if a in 'ab':
                demand(ab.setdefault((a,frozenset(h)),yes)==yes)
            elif a=='c':
                demand('a'not in y and yes==(y+'a'in Y))
            elif 'a'not in h:
                demand('c'not in y and yes==(y+'c'not in Y))
            else:demand(not yes)
            if yes:demand(pi(h+a)==y+IMAGE[a]in Y)

def controller(kind):
    isY=kind=='Y'
    bit=kind=='R'
    L=Y if isY else X
    letters='abc'if isY else'abcd'
    def run(h):
        state=0
        for n,a in enumerate(h):
            if isY:
                state=2 if a=='c' or state==2 else 1
            elif bit:
                state=int(a!='a' and not (a=='b' and 'a'in h[:n]))
            elif a=='a':state=int(state==2)
            elif a=='b':state=1+(state==1)
            else:state=1
        return state
    G,U,t={},{},{h:run(h)for h in L}
    for h,s in t.items():
        for a in letters:
            if a in h:continue
            yes=h+a in t
            k=s,a,frozenset(h).intersection(''if isY else mask[a])
            demand(G.setdefault(k,yes)==yes,'guard',kind,k)
            if yes:
                z=s,a,bit and a=='b'and 'a'in h
                demand(U.setdefault(z,t[h+a])==t[h+a],'update',kind,z)
    demand(t['abc']==t['acb']if isY else t['cab']==t['cba'])
    demand(set(t.values())==set(range(2 if bit else 3)))
    return t

def check():
    project()
    T={c:controller(c)for c in 'XYR'}
    counts=[]
    for i in range(6):
        for j in range(6-i):
            kinds='X'*(5-i-j)+'Y'*j+'R'*i
            n=0
            reached=set()
            for row in product(*(T[c]for c in kinds)):
                reached.add(tuple(T[c][h] for c,h in zip(kinds,row)))
                n+=1
            demand(len(reached)==2**i*3**(5-i))
            counts.append([kinds,n,len(reached)])
    return counts

if __name__=='__main__':print(check())
