"""Cost of post-fire observation. Commands use integer masks, in base ten or hex."""
import argparse,json
from basis import need
import returns,order,multiplier,transport

def compare(details=False):
    a=order.realizations()
    q=returns.star((1,3,6),(1,1,3),1,details)
    need(q['exact']==23,'context')
    lo=order.dual()
    result=dict(supports=[3,3,5,5,6,6,7,7],pack=41,history=43,erased=45,
        context=dict(supports=[1,3,6,6,6,7],factor=23,history=23*43,erased=23*45),
        # Named order within the tables below is d0,d1,a0,a1,b0,b1,c0,c1.
        named_order=['d0','d1','a0','a1','b0','b1','c0','c1'],
        square=a['43']['named']['square'],split=len(a['43']['named']['split']),
        widths={'43':2,'44':2,'45':1},dual=lo)
    if details:result.update(machines=a,context_certificate=q)
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    s=p.add_mutually_exclusive_group(required=True)
    s.add_argument('--four',action='store_true',help='four additive realizations')
    s.add_argument('--eight',action='store_true',help='sharp record threshold and counterexample')
    s.add_argument('--copies',type=int,metavar='Q',help='cost bounds from 1 to Q')
    s.add_argument('--late',type=lambda x:int(x,0),nargs='+',help='one supported-registration mask per return')
    p.add_argument('--detail',action='store_true',help='include complete reachable tables if available')
    a=p.parse_args()
    if a.four:
        v=returns.four()
        if not a.detail:del v['tables']
    elif a.eight:v=compare(a.detail)
    elif a.copies is not None:
        v=dict(pair=multiplier.verify(),whole=transport.check(),powers=transport.powers_report(a.copies))
    else:v=returns.gen(a.late,a.detail)
    print(json.dumps(v,ensure_ascii=True,indent=2))

if __name__=='__main__':main()
