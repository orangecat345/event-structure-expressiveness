"""Run one of the finite experiments. Masks are nonnegative integers.
All emitted counts are exact. --late supplies the simulator, not the decoder.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import adaptive,basis,rankcounts,condition,forest,pricing

def run(n,L,cap,low,high,detail):
    high=n if high is None else high
    m=len(L)
    W=basis.sample(n,L,low,high)
    if not detail:W.pop('batches')
    result=dict(wait=W)
    if low==0 and high==n:result['budget']=adaptive.demo(n,L,detail)
    if low in (0,1) and high==n:
        result['price_only']=pricing.solve(n,m,lambda s:n-s.bit_count()+sum(not t&s for t in L),bool(low))
    if n<=16:
        Y=rankcounts.weights(n,L)
        k=rankcounts.width(n,m,low,high)
        R=rankcounts.from_counts(Y,k)
        sol=rankcounts.census_decode(n,R,low,high)
        result['ranks']=dict(anonymous=R[0],price_width=rankcounts.price_width(n,m,low,high),
            **sol)
        obs=forest.counts(Y)
        result['census']=obs
        result['forest']=forest.recover(obs,detail)
        if cap is not None:result['cut']=condition.demo(n,L,min(cap,n-1))
    elif forest.collapsed_forest(n,L):
        result['forest']=forest.recover(forest.simulate(n,L),detail)
    else:result['census']='skipped: cube simulator size, no decision'
    return result

def main():
    cli=ArgumentParser(description=__doc__)
    g=cli.add_mutually_exclusive_group(required=True)
    g.add_argument('--late',type=lambda x:int(x,0),nargs='+',help='realization, one mask per return')
    g.add_argument('--forest',type=Path,help='JSON with n,total,one,pairs and full or empty')
    g.add_argument('--marked',type=Path,help='JSON with n and counts keyed by decimal marks')
    g.add_argument('--work',type=Path,help='JSON with n,m and work keyed by decimal masks')
    g.add_argument('--bounds',metavar='M',type=int,help='unrestricted query bounds with M returns')
    g.add_argument('--observed',action='store_true',help='read anonymous posets from the earlier study')
    cli.add_argument('--n',type=int)
    cli.add_argument('--cut',type=int,help='try all cuts through this size, for n<=16')
    cli.add_argument('--low',type=int,default=0)
    cli.add_argument('--high',type=int)
    cli.add_argument('--detail',action='store_true')
    a=cli.parse_args()
    if a.late is not None:
        if a.n is None:cli.error('--n required, isolated inputs must be counted')
        out=run(a.n,a.late,a.cut,a.low,a.high,a.detail)
    elif a.bounds is not None:
        if a.n is None:cli.error('--n required')
        out=adaptive.estimate(a.n,a.bounds)
    elif a.observed:
        import audit
        out=audit.observed()
    else:
        obj=json.loads((a.forest or a.marked or a.work).read_text(encoding='utf-8-sig'))
        if a.forest:out=forest.recover(obj,a.detail)
        elif a.marked:
            out=rankcounts.census_decode(obj['n'],{int(i):z for i,z in obj['counts'].items()},a.low,a.high)
        else:
            data={int(i):z for i,z in obj['work'].items()}
            if a.low==0 and a.high is None:
                out=adaptive.recover(obj['n'],obj['m'],data.__getitem__,a.detail)
            else:
                hi=obj['n'] if a.high is None else a.high
                out=basis.recover(obj['n'],obj['m'],a.low,hi,data.__getitem__)
    print(json.dumps(out,indent=2,ensure_ascii=True))

if __name__=='__main__':main()
