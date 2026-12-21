"""Independent replay of the positive-hint (RUP) subset of text LRAT."""
from pathlib import Path


def check(clauses,path):
    if not __debug__:raise RuntimeError('Enable assertions')
    db={i:c for i,c in enumerate(clauses,1)}
    count=0
    with Path(path).open('rb') as lines:
        for line in lines:
            parts=line.split()
            if parts[1]==b'd':
                for i in parts[2:-1]:db.pop(int(i),None)
                continue
            seq=list(map(int,parts))
            k=seq.index(0)
            index,lemma=seq[0],seq[1:k]
            assert index>0 and index not in db and seq[-1]==0
            # Assume the lemma false. Each hint must force a unit or conflict.
            false=set(lemma)
            for j in seq[k+1:-1]:
                assert j>0
                unit=0
                for lit in db[j]:
                    if lit in false:continue
                    assert not unit
                    unit=lit
                if not unit:break
                false.add(-unit)
            else:raise ValueError('No conflict for lemma '+str(index))
            db[index]=lemma
            count+=1
            if not lemma:return count
    raise ValueError("No empty clause")
