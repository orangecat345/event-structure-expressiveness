"""Fast checks. Regenerate the long refutations separately with proof.py."""
from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess

from cnf import H, CORNERS, TYPES, ARCS, construct
from product import L, ACTIONS, TABLE, audit, norm, put
from proof import compile_checker, controls
from map_xy import check as check_projection

ROOT=Path(__file__).resolve().parent
LOCAL=('','b','d','c','da','ca','cb','cab')
REFUTATIONS={
    (11,7):'7dfea928898918fd6ba9d74a77d5e741e674eff520c8f3434b7e13f02cfc81f6',
    (16,3):'bc7087416e578d60126d7f8756637626c9aeaa957eeca7683267cb2df85aa69e',
    (17,3):'09138a6ca6d1b09ba25722a1974d07501ffa8786f476e3cf396488e3b55fed23',
}


def check_reduction():
    assert set(LOCAL)=={norm(h) for h in L if h!='dac'}
    for j,h in enumerate(LOCAL):
        for a,e in enumerate(ACTIONS):
            target=norm(h+e)
            assert ARCS[j][a]==(LOCAL.index(target) if target in LOCAL else -1)
        possible=[]
        for label,(c,d) in enumerate([(True,True),(False,False),(True,False)]):
            if 'c' not in h and c!=(h+'c' in L):continue
            if 'd' not in h and 'a' not in h and d!=(h+'d' in L):continue
            possible.append(label)
        assert tuple(possible)==TYPES[j]
    assert set(H)==set(product(range(8),repeat=3)) and len(H)==512


def positive(radices,tmp):
    # Independently produce the complete assignment including auxiliary bits.
    blocks={h:set() for h in H}
    for words in product(L-{'dac'},repeat=3):
        q=(0,0,0)
        for i,word in enumerate(words):
            for e in word:
                q=put(q,i,TABLE[radices[i]][e][q[i]])
        blocks[tuple(LOCAL.index(norm(w)) for w in words)].add(q)
    def column(q):
        return [q[i]==x for i in range(3) for x in range(2)]+[q in blocks[h] for h in H]
    extra=set.union(*blocks.values())-set(CORNERS)
    codes=CORNERS+sorted(extra,key=column,reverse=True)
    k,w=len(codes),max(map(len,blocks.values()))
    path=tmp/'positive.cnf'
    c=construct(k,w,path)
    opts={h:[q for q in codes if q in extra or all(q[i] in TYPES[x] for i,x in enumerate(h))] for h in H}
    def value(tag,u,v,t=None):
        if tag=='R':return codes[v] in blocks[u]
        if tag=='M':return codes[u][v]==t
        if tag=='T':
            i,a=divmod(v,4)
            q=codes[u]
            return put(q,i,TABLE[radices[i]][ACTIONS[a]][q[i]])==codes[t]
        if tag=='seen':return sum(q in blocks[u] for q in opts[u][:v])>=t
        if tag=='lex':return column(codes[u])[:v+1]==column(codes[u+1])[:v+1]
        raise ValueError(tag)
    truth={j if value(*key) else -j for key,j in c.keys.items()}
    with path.open() as f:
        assert f.readline().split()==['p','cnf',str(len(truth)),str(c.size)]
        for row,line in enumerate(f,1):
            clause=list(map(int,line.split()))
            assert clause[-1]==0 and not truth.isdisjoint(clause[:-1]), (row,clause)
        assert row==c.size
    print('positive assignment verified',k,w)


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    for cmd in (['lean','--version'],['lean','Reach.lean']):
        out=subprocess.check_output(cmd,cwd=ROOT,encoding='utf8')
        if 'sorryAx' in out or 'warning:' in out:raise RuntimeError(out)
        print(out,end='')
    check_reduction()
    check_projection()
    print('restriction, fresh queries and local steps OK')
    with TemporaryDirectory() as temp:
        tmp=Path(temp)
        controls(tmp,compile_checker(tmp))
        for i in range(4):
            r=(3,)*i+(2,)*(3-i)
            print('full classes, pairs, K, W',audit(r))
            positive(r,tmp)
        for point,expected in REFUTATIONS.items():
            path=tmp/'lower.cnf'
            construct(*point,path)
            assert sha256(path.read_bytes()).hexdigest()==expected
            print('formula hash verified',point)
    print('Long UNSAT proofs not run in this fast test. See proof.py.')


if __name__=='__main__':main()
