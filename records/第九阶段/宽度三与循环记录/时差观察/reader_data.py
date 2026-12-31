"""Supply actual per-row times for the book. Mode 1. No interpolation."""
from readings import *
BOOK=HERE.parent/'校订本'/'书稿'/'时差数据.json'
def make():
    out={}
    rows=load()
    for c in CORNERS:
        out[c]={}
        for d in NAMES.values():
            a=sorted((r for r in rows if r.corner==c and r.design==d and
                      r.mode==1 and r.x==0 and r.y==1),key=lambda r:r.drive)
            need([r.drive for r in a]==list(range(-4000,4001,25)))
            out[c][d]=[[r.row,r.skew,r.width,r.width1,r.lag,r.duration,r.lag2,r.duration2,
                     r.takes,r.outputs,cls(r)]for r in a]
    return (json.dumps(out,separators=(',',':'))+'\n').encode('utf8')
if __name__=='__main__':
    s=make()
    if '--write'in sys.argv:BOOK.write_bytes(s)
    need(BOOK.read_bytes()==s)
    print(BOOK.name,len(s),digest(s))
