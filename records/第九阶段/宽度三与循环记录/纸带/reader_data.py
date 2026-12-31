"""Data for two offline labs. Read-only apart from an explicit --write."""
from probe import demo,compile_cpp,A,B,Path,tempfile,json,HERE,sys
from incidence import patterns,require
FILE=HERE.parent/'校订本'/'书稿'/'研究实验.json'
def table(study):
    row={}
    for (z,s),edges in study.graph.items():
        out=row.setdefault(str(s),[None]*3)
        for i,(_,t) in edges.items():
            # The first experiment has repeated labels in different phases.
            # Use the full (address,axis,action) key even though the tape index is known.
            if out[i] is None:out[i]={}
            key=str(study.tapes[i][z[i]])
            require(out[i].setdefault(key,t)==t)
    return dict(start=study.reset,tapes=study.tapes,totals=sorted((k,str(v))for k,v in study.finals.items()),
                transitions=row)
def get():
    with tempfile.TemporaryDirectory()as tmp:
        exe=compile_cpp('replay.cpp',tmp)
        app={}
        for w in (3,5):
            exp=demo(tmp,w,exe)
            study=table(exp)
            require(len(patterns(exp))==(2 if w==3 else 169))
            app[str(w)]=study
    return json.dumps(app,separators=(',',':'),sort_keys=True)+'\n'
if __name__=='__main__':
    data=get()
    if '--write'in sys.argv:
        FILE.write_text(data,encoding='utf8',newline='\n')
    require(FILE.read_text('utf8')==data)
    print(FILE.name,len(data),[(w,len(s['transitions']))for w,s in json.loads(data).items()])
