"""Read a term or a generated network back into constructive event rules."""
from pathlib import Path
import argparse,json,re
from translate import (interpret,execute,alphabet,diamonds,report,validate,words)
from inverse import prime,bundle,tables


def parse(text,csp):
    """Grammar for the generated binary expressions, no host-language evaluation."""
    op,choice,parallel,stop=('->','[]','|||','STOP') if csp else ('.','+','||','delta')
    tokens=iter(re.findall(r'->|\[\]|\|\|\|?|[A-Za-z0-9_]+|[^\s]',text))
    def node():
        a=next(tokens)
        if a==stop:return ('stop',)
        if a=='(':
            left=node()
            sep=next(tokens)
            assert sep in (choice,parallel)
            right=node()
            assert next(tokens)==')'
            return ('choice' if sep==choice else 'par',left,right)
        assert len(a)==1 and a.isalnum() and next(tokens)==op
        return ('prefix',a,node())
    result=node()
    assert next(tokens,None) is None
    return result


def network(rows,csp):
    local=[]
    for A,expr in rows.items():
        L,D=interpret(parse(expr,csp))
        assert not D and set(alphabet(L))<=set(A)
        local.append(L)
    return execute(None,tuple(rows),not csp,local)


def recheck(item,L,D):
    for csp in (True,False):
        text=item['pure_CSP' if csp else 'pure_PA']
        if text:assert interpret(parse(text,csp))==(L,D)
        rows=item.get('CSP_leaves' if csp else 'PA_leaves_before_offer_renaming')
        if rows is not None:assert network(rows,csp)==(L,D)


def reconstruct(L,D):
    validate(L,D)
    out=dict(maximal=sorted(h for h in L if not any(h+e in L for e in alphabet(L))),
             marks=sorted(D),maximal_marking=D==diamonds(L))
    if not out['maximal_marking']:return out
    p=prime(L)
    if p is not None:out['PES']={'cause_covers':sorted(p[0]),'minimal_conflict':sorted(p[1])}
    rows=tables(L)
    if rows is not None:
        out['CDES_enabled']={''.join(sorted(C)):sorted(row) for C,row in rows.items()}
    for kind in ('BES','EBES','DES'):
        rules=bundle(L,kind)
        if rules is None:continue
        block,clauses=rules
        out[kind]={e:{'blocked_by':sorted(block[e]),'must_hit':[''.join(sorted(S)) for S in clauses[e]]}
                   for e in block}
    return out


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('style',choices=('CSP','PA'))
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--term',help='generated pure fragment with explicit binary parentheses')
    g.add_argument('--network',help='JSON object mapping component alphabet to sequential expression')
    g.add_argument('--example',help='reconstruct a network from evidence.json, e.g. Z')
    arg=p.parse_args()
    csp=arg.style=='CSP'
    if arg.term:sem=interpret(parse(arg.term,csp))
    else:
        if arg.example:
            row=json.loads(Path(__file__).with_name('evidence.json').read_bytes())['examples'][arg.example]
            src=row['CSP_leaves' if csp else 'PA_leaves_before_offer_renaming']
        else:src=json.loads(arg.network)
        sem=network(src,csp)
    print(json.dumps(reconstruct(*sem),indent=2,sort_keys=True))
