"""Standalone proof checker for both seven-question results, standard library only.

Input: seven.json.xz. No imports from search, no dependencies on the synthesis.
The separate projection theorem explains how to condense physical tape labels.
"""
from pathlib import Path
from itertools import combinations,product
from collections import Counter
import sys,lzma,json
def check(h,why='bad certificate'):
    if not h:raise ValueError(why)
def truth(name):
    # Dictionary of all interleavings of only the relevant occurrences.
    if name=='three':
        chains=[[7,8,9,19,20,21,31,32]]*2
    else:
        check(name=='window')
        chains=[[7,9,19,20]]*3
    q=len(chains)
    tests=[(i,a,j,b)for i,j in combinations(range(q),2)for a in chains[i] for b in chains[j]]
    places=[[0]*len(c) for c in chains]
    read=[0]*q
    n=sum(map(len,chains))
    data={}
    def visit(k):
        if k==n:
            if name=='three':
                # Apply the rule in the order of the two lists, independently.
                gone=[0,0]
                fixed=pending=None
                for t,i,u in sorted((time,i,u%3)for i,a in enumerate(places)for u,time in enumerate(a)):
                    if u==0:
                        gone[i]=1
                        if gone[1-i]and fixed is None:pending=i
                    elif u==1 and pending==i:
                        fixed=i;pending=None
                    elif u==2:
                        gone[i]=0;pending=None
                        if fixed==i:fixed=None
                check(fixed is not None)
                v=fixed
            else:
                edges={(i,j)for i,j in product(range(3),repeat=2)if i!=j and
                         places[j][0]<places[i][2]<places[i][3]<places[j][1]}
                winner=[i for i in range(3)if sum(x==i for x,y in edges)==2]
                v=53695 if not winner else 71788 if len(edges)==3 else [71399,54049,53702][winner[0]]
            bits=0
            for i,j in reversed(list(combinations(range(q),2))):
                for a in reversed(places[i]):
                    for b in reversed(places[j]):bits=(bits<<1)+int(a>b)
            check(bits not in data)
            data[bits]=v
            return
        for i in range(q):
            if read[i]<len(chains[i]):
                places[i][read[i]]=k
                read[i]+=1;visit(k+1);read[i]-=1
    visit(0)
    check(len(data)==(12870 if name=='three'else 34650))
    return tests,data

def verify(name,entry):
    tests,data=truth(name)
    # Upper bound. Each branch checks an actual strict comparison of occurrences.
    histogram=Counter()
    for mask,correct in data.items():
        t=entry['strategy'];d=0
        while isinstance(t,list):
            query,x,y=t
            flag=tests.index(tuple(query))
            t=y if (mask>>flag)&1 else x
            d+=1
        check(d<=7 and type(t)==int and t==correct,'illegal strategy')
        histogram[d]+=1
    check(max(histogram)==7)
    # Lower bound. Every record (d,u,v) describes a nonempty family on which
    # depth d is impossible. u marks columns uniformly 0, v uniformly 1.
    proof=entry['lower'];full=(1<<len(tests))-1
    edges=proof['edges']
    for a,j in edges:
        check(0<=j<len(tests)and not(a>>j)&1 and data[a]!=data[a|(1<<j)],'bad witness')
    info=[];branches=0
    for row in proof['proof']:
        level,select=row[:2]
        check(type(level)==int and 0<=level<=6)
        u=v=full
        if len(row)==2:
            check(len(select)==1<<level)
            axes=set()
            for n in select:
                check(0<=n<len(edges))
                x,j=edges[n]
                # The two masks differ in one place only. An adequate tree
                # needs at least one internal node labelled j for every j.
                axes.add(j)
                u&=~(x|1<<j)
                v&=x
            check(len(axes)==len(select),'repeated indispensable question')
        else:
            check(len(row)==3 and not select and level>0 and len(row[2])==len(tests))
            for j,n in enumerate(row[2]):
                check(0<=n<len(info))
                kd,a,b=info[n]
                check(kd==level-1 and ((a|b)>>j)&1,'insufficient child')
                # One answer of query j keeps this entire child family.
                u&=a;v&=b
                branches+=1
        check(not u&v)
        info.append((level,u,v))
    check(proof['depth']==info[-1][0]==6)
    return dict(compressed_words=len(data),legal_queries=len(tests),witnesses=len(edges),
                lower_nodes=len(info),checked_branches=branches,upper_by_depth=sorted(histogram.items()))
def audit(path):
    doc=json.loads(lzma.decompress(Path(path).read_bytes()))
    check(set(doc)=={'three','window'})
    return {key:verify(key,row)for key,row in doc.items()}
if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    path=folder/'evidence'/'seven.json.xz'
    if not path.exists():path=folder/'seven.json.xz'
    print(audit(sys.argv[1]if len(sys.argv)>1 else path))
