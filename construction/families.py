"""Reproduce all 24 fronts. Verify each returned controller by traversal."""
from pathlib import Path
import json,sys
from controllers import verify
from frontier import frontier

PATH=Path(__file__).with_name('fronts.json')


def families():
    for kind in ('fifo','route'):
        for n in range(1,7):
            for fixed in (True,False):
                yield f"{kind}{n}-{'fixed' if fixed else 'multi'}",kind,n,fixed


def compute():
    out={}
    for name,kind,n,fixed in families():
        sol=frontier(kind,n,fixed,timeout=360)
        print(name,list(sol),flush=True)
        out[name]=list(sol.values())
    return out


def points(data):
    result={}
    for name,kind,n,fixed in families():
        rows=data[name]
        assert all((c['kind'],c['n'],c['fixed'])==(kind,n,fixed) for c in rows)
        result[name]=[verify(c)[:3] for c in rows]
        assert result[name]==[(c['m'],c['H'],c['D']) for c in rows]
    assert set(data)==set(result)
    return result


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    data=compute()
    costs=points(data)
    if sys.argv[1:]==['--write']:
        PATH.write_bytes(('{\n'+',\n'.join(json.dumps(k)+': '+json.dumps(v,separators=(',',':'))
                                          for k,v in data.items())+'\n}\n').encode())
    assert costs==points(json.loads(PATH.read_bytes()))
    print('All frontiers match.')
