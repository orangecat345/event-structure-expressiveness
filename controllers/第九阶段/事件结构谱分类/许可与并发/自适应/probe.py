"""Reconstruction given a random-access full-row oracle on a Boolean cube.
Simulate by supplying an integer-mask table, a JSON list of length 2**n.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import readrows,cuts,middle
from readrows import bits,need

def ask(n,read,method):
    if method=='cuts':return cuts.compose(n,cuts.screen(n,'even'),read)
    if method=='middle':return middle.learn(n,read)
    if method=='two':return readrows.two(n,read)
    return readrows.learn(n,read,method)

def example(n,i):
    """One column allows the empty and full rows only. All other columns are free."""
    need(2<=n<=16 and 0<=i<n,'example parameters')
    U=(1<<n)-1;e=1<<i
    return [(U^x) & (~e if x and x!=(U^e) else U) for x in range(U+1)]

def replay(W,method):
    n=readrows.check(W)
    log=[]
    def read(x):
        log.append(x)
        return W[x]
    a=ask(n,read,method)
    need(a['table']==list(W),'bad reconstruction')
    need(log==[x for phase in a['phases']for x,y in phase]
         and len(log)==len(set(log))==a['queries'],'bad log')
    return a

def main():
    p=ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--table',type=Path,help='JSON mask list')
    g.add_argument('--example',type=int,help='number of events, 2 to 16')
    p.add_argument('--column',type=int,help='exceptional column, zero based, defaults to the last')
    p.add_argument('--method',choices=('middle','two','three','core','cuts'),default='middle')
    p.add_argument('--detail',action='store_true')
    a=p.parse_args()
    if a.table:W=json.loads(a.table.read_text(encoding='utf-8-sig'))
    else:W=example(a.example,a.column if a.column is not None else a.example-1)
    Z=replay(W,a.method)
    if not a.detail:
        Z=dict(n=Z['n'],method=Z['method'],queries=Z['queries'],batches=list(map(len,Z['phases'])))
    print(json.dumps(Z,indent=2))

if __name__=='__main__':main()
