"""Two adaptive experiments. Save seven-comparison trees and six-level obstructions.

Each proof node refutes a depth on a small set of differently-labelled
edges. A base node chooses at least 2^d different indispensable questions.
An inductive node exhibits one unsolvable branch of EVERY possible query.
"""
from functools import lru_cache
from pathlib import Path
from itertools import combinations
from collections import Counter
import lzma,json
from decide import Tree,projections,windows
from lengths import owner,physical,lengths
from incidence import require
HERE=Path(__file__).resolve().parent
EVID=HERE/'evidence'
FILE=EVID/'seven.json.xz'
def relay():
    return Tree(*projections([8,8],lambda w:owner(w,2)))
def physical_test(topic,query):
    i,a,j,b=query
    def index(k,v):return [7,9,19,20][v] if topic=='window'else physical((k,v))[1]
    return i,index(i,a),j,index(j,b)
def convert(topic,tree):
    if type(tree)==int:return tree
    p,x,y=tree
    return (physical_test(topic,p),convert(topic,x),convert(topic,y))
def obstruction(t,d):
    # proof by induction, bottom up, retain witnesses only.
    pool=[];witness=[]
    def add(a,c):
        n=len(pool);pool.append(a);witness.append(c)
        return n
    @lru_cache(None)
    def lose(b,k):
        selected=[]
        for j,v in t.gates.items():
            eligible=b&v
            if eligible:selected.append(eligible&-eligible)
            if len(selected)==(1<<k):
                return add([k,[x.bit_length()-1 for x in selected]],sum(selected))
        if not b:return None
        moves=[]
        for j,(left,right) in enumerate(t.cover):
            a=b&left;c=b&right
            if a.bit_count()<c.bit_count():a,c=c,a
            moves.append((a.bit_count()+c.bit_count(),j,a,c))
        claims=[None]*len(moves);used=0
        for _,p,a,c in sorted(moves):
            v=lose(a,k-1)
            if v is None:v=lose(c,k-1)
            if v is None:return None
            claims[p]=v;used|=witness[v]
        return add([k,[],claims],used)
    root=lose(t.all,d)
    require(root is not None)
    lose.cache_clear()
    # Remove dead branches, redundant nodes, and unreferenced edges.
    nodes={};used={};proof=[];edges=[]
    def prune(n):
        row=pool[n]
        if len(row)==2:
            z=[]
            for a in row[1]:
                if a not in used:
                    used[a]=len(edges);edges.append(t.edges[a])
                z.append(used[a])
            code=(row[0],tuple(z))
        else:
            code=(row[0],(),tuple(prune_cached(i)for i in row[2]))
        if code not in nodes:nodes[code]=len(proof);proof.append(code)
        return nodes[code]
    prune_cached=lru_cache(None)(prune)
    n=prune_cached(root)
    require(n==len(proof)-1)
    return dict(depth=d,edges=edges,proof=proof)
def generate():
    out={}
    for name,t in [('three',relay()),('window',windows())]:
        require(t.depth(critical_only=True)==7)
        answer=convert(name,t.root)
        require(t.depth()==7)
        obj=obstruction(t,6)
        out[name]=dict(strategy=answer,lower=obj)
    return out
def dump(out):return (json.dumps(out,separators=(',',':'))+'\n').encode('ascii')
def run(write=False):
    out=generate()
    byte=dump(out)
    if write:
        EVID.mkdir(exist_ok=True)
        FILE.write_bytes(lzma.compress(byte,preset=6))
    require(lzma.decompress(FILE.read_bytes())==byte)
    return {k:dict(proof_nodes=len(s['lower']['proof']),edges=len(s['lower']['edges']))for k,s in out.items()}
if __name__=='__main__':
    import sys
    print(run('--write'in sys.argv))
