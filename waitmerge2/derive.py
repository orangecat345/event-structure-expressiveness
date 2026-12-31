"""Archived finite process GES -> anonymous matrix -> private marks and pulse functions.
No RTL files or costs from a gate library are read in this stage.
"""
from itertools import product, permutations, combinations
from common import need, read_json
import source, recover, kernel

def identify(M,k):
    ins,F,B,early,arcs,dec=recover.infer(M,k)
    need(len(ins)==2 and not early,'expected two arrivals without early re-entry')
    return ins,F,B

def permute(M,roles):
    n=0
    for rr in permutations(range(1,len(M))):
        r=(0,)+rr
        for p in permutations(range(len(M[0]))):
            mat=[None]*len(M)
            for i,row in enumerate(M):
                vals=[None]*len(row)
                for j,x in enumerate(row):
                    vals[p[j]]=r[x] if x>=0 else -1
                mat[r[i]]=vals
            ins,F,B=identify(mat,kernel.solve(mat))
            need((ins,F,B)==(sorted(p[x] for x in roles[0]),p[roles[1]],p[roles[2]]),'permutation')
            n+=1
    return n

def private(M,roles):
    """Exhaust arbitrary Boolean state markings. An arrival may write only
    its own bank. B clears, F never changes a persistent mark. Initially zero.
    No up-front requirement to distinguish the two one-input states.
    """
    ins,F,B=roles
    edges=kernel.prepare(M)
    ready=[int(row[F]>=0 or row[B]>=0) for row in M]
    marks=[]
    for i in ins:
        for bits in product((0,1),repeat=len(M)-1):
            m=(0,)+bits
            if all(m[u]==m[v] for u,a,v in edges if a not in (B,i)) and any(m):
                updates={(m[u],m[v]) for u,a,v in edges if a==i}
                if len(updates)==len({x for x,y in updates}):
                    marks.append((i,m))
    counts=[]
    for size in range(len(marks)+1):
        viable=[]
        for basis in combinations(marks,size):
            codes=list(zip(*(m for i,m in basis))) if size else [()]*len(M)
            table={}
            if all(table.setdefault(''.join(map(str,z)),y)==y for z,y in zip(codes,ready)):
                viable.append(dict(owners=[i for i,m in basis],codes=codes,read=table))
        counts.append([size,len(viable)])
        if viable:
            return dict(ready=ready,marks=marks,search=counts,optimal=viable)
    raise ValueError('no private solution')

def formulae(sol):
    # Stable sample immediately after any accepting subset. Either incoming
    # pulse may have already fallen, but a high request implies its mark.
    names=['q0','q1','i_drive0','i_drive1']
    rows=list(product((0,1),repeat=4))
    table=sol['read']
    wanted=[int(table[f'{a}{b}'] and (c or d)) for a,b,c,d in rows]
    care=[c<=a and d<=b for a,b,c,d in rows]
    def var(i):
        return tuple(row[i] for row in rows)
    # Minimal number of 2-input positive gates; dynamic programming over full
    # truth tables, retaining one canonical expression per function and size.
    levels=[{var(i):s for i,s in enumerate(names)}]
    found=[]
    log=[]
    for k in range(4):
        if k:
            current={}
            for i in range(k):
                for x,s in levels[i].items():
                    for y,t in levels[k-1-i].items():
                        for op in ('&','|'):
                            z=tuple((a&b) if op=='&' else (a|b) for a,b in zip(x,y))
                            if any(z in prev for prev in levels):
                                continue
                            w='('+s+' '+op+' '+t+')'
                            if z not in current or w<current[z]:
                                current[z]=w
            levels.append(current)
        for z,s in levels[k].items():
            if all(not ok or x==y for ok,x,y in zip(care,wanted,z)):
                found.append(dict(expression=s,bits=''.join(map(str,z)),strict=list(z)==wanted,
                                  exchange_symmetric=all(z[pos]==z[rows.index((b,a,d,c))]
                                     for pos,(a,b,c,d) in enumerate(rows))))
        log.append([k,len(levels[k]),len(found)])
        if found: break
    # Each variable has a sensitized edge on the care set. Even for a DAG of
    # fan-in <=2 a 4-leaf output cone needs >=3 internal gates.
    evidence={}
    for i,n in enumerate(names):
        for j,r in enumerate(rows):
            p=j^(1<<(3-i))
            if care[j] and care[p] and wanted[j]!=wanted[p]:
                evidence[n]=[j,p]
                break
    need(len(evidence)==4 and k==3,'support/lower bound')
    return dict(order=names,settled=[[''.join(map(str,r)),value if ok else None]
                    for r,value,ok in zip(rows,wanted,care)],essential=evidence,search=log,
                functions=sorted(found,key=lambda r:r['bits']))

def datapath(d):
    hits=[i for i in range(len(d['widths'])-1) if all(r[-1]==r[i] for r in d['rows'])]
    need(len(hits)==1,'cannot select a unique passthrough')
    return hits[0]

def main():
    g = read_json('model/source.ges.json')
    d = source.project(g)
    record = read_json('model/roles.json')
    expected = dict(record['projection'])
    expected.pop('sources')
    need(d == expected, 'valued GES projection')
    M = d['matrix']
    k = recover.isolated(M)
    roles = identify(M,k)
    marks = private(M,roles)
    need(len(marks['optimal']) == 1, 'private optimum')
    actual = dict(full=recover.summary(M,k,True), permutations=permute(M,roles),
                  private=marks, pulse=formulae(marks['optimal'][0]),
                  selected_data=datapath(d))
    import json
    for key, value in json.loads(json.dumps(actual)).items():
        need(value == record[key],key)
    print('GES -> anonymous matrix -> marks -> pulse functions OK', d['aggregate_valued_checks'])
    return record

if __name__ == '__main__':
    main()
