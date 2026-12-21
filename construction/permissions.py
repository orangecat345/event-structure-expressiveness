"""All 12 reads for the diamond witness. Search history colourings directly."""
from itertools import product

W=['','a','b','ab','ac','bc','abc','acb','bca']
E='abc'
READS=[kind+e+f for kind in 'GU' for e in E for f in E if f!=e]


def constraints(k):
    # Initial colour fixed by symmetry. Merge abc with acb.
    patterns=set()
    free=[w for w in W if w not in ('','acb')]
    for tail in product(range(k),repeat=len(free)):
        code={'':0,**dict(zip(free,tail))}
        code['acb']=code['abc']
        groups={}
        for w in W:
            for e in E:
                if e in w:continue
                groups.setdefault(('G'+e,code[w]),[]).append((set(w),w+e in W))
                if w+e in W:
                    groups.setdefault(('U'+e,code[w]),[]).append((set(w),code[w+e]))
        clauses=set()
        for (entry,z),rows in groups.items():
            for i,(past,val) in enumerate(rows):
                for other,x in rows[:i]:
                    if x!=val:
                        clauses.add(sum(1<<READS.index(entry+e) for e in past^other))
        if 0 not in clauses:patterns.add(tuple(sorted(clauses)))
    return patterns


def report(k):
    pats=constraints(k)
    good={mask for mask in range(1<<len(READS))
          if any(all(mask&c for c in p) for p in pats)}
    mins=sorted(m for m in good if all(m^(1<<i) not in good
                                      for i in range(len(READS)) if m>>i&1))
    assert all(any(m&u==u for u in mins)==(m in good) for m in range(4096))
    return len(good),[','.join(r for i,r in enumerate(READS) if m>>i&1) for m in mins]


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for k in (1,2):print('K <=',k,*report(k))
