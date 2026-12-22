"""Render the project TeX sources in conference-mode IEEEtran.

The generated TeX files are independently compilable given the supplied
LICENSE and a full TeX Live installation. Regenerate after editing a paper.
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from subprocess import run, PIPE, STDOUT
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import re
from columns import custom,artwork

HERE=Path(__file__).resolve().parent
PAPER=HERE.parent
ROOT=PAPER.parent
TITLES={
    'main':'What Can a Guarded Event Model Express?',
    'memory':'What Must a Guarded Event System Remember?',
    'records':'When Must a Controller Remember Event Order?',
    'spectrum':'Single-Start and Multi-Start Memory Rates',
    'contexts':'Testing Memory Spectra with Prime Event Structures',
    'surplus':'How Many Starts Must Survive? Two Limits of Independent Memory Tests',
    'wires':'The Price of a Read Link in a Concurrent Controller',
    'attainment':'When Is a Minimum Memory Rate First Attained?',
}
KEYWORDS={
    'attainment':'Event structures, controller memory, concurrency, state complexity, asymptotic spectra',
    'main':'Event structures, expressiveness, timed behaviour, probability, local observations',
    'memory':'Event structures, finite memory, fractional colouring, parallel composition',
    'records':'Concurrency, event order, finite memory, entropy, controller synthesis',
    'spectrum':'Asymptotic spectra, concurrency, finite memory, retention, entropy',
    'contexts':'Prime event structures, controller synthesis, independent tests, asymptotic spectra',
    'surplus':'Prime event structures, retention, strict convergence, memory spectra',
    'wires':'Event structures, concurrent controllers, vertex covers, read permissions, memory spectra',
}
CAPTIONS={
    'attainment':['First attainment for two write interfaces on the same twenty events.',
       'Probe rules and observations','Inputs to the writes before optional gate reads',
       'Three joint histories sharing a code. The chosen bits are missing in the two outer histories.',
       'Single-gate states with additional reads',
       'Disjoint code sets at $d=2$. Each label includes all marker pairs.',
       'Assignment for gate writes with an opposite gate input',
       'Distribution of labels in opposite active and passive states',
       'Slots for $m=8$. The shaded pairs in teal form the passive sets.',
       'Start assignments before the right selection',
       'Payloads after the right selection',
       'Three test responses at the early probe',
       'Four starts for the early probe before selection'],
    'main':['Representable families in the finite census','Selected Lean declarations by proof obligation'],
    'memory':['Two histories with equal occurred sets and different future tests.'],
    'records':['Codes at the ten local histories','Partitional constraints and clique bounds',
       'The exact width curve for three independent copies.','Minimum width as a function of the code budget',
       'The two batches of local histories','Local readouts used in the recovery argument.',
       'One-copy partitions by code count','Upper bounds across the retention cuts'],
    'spectrum':['Favourite partners on the pentagon and the unmatched preference.',
       'A controller and its fresh guards','A branch of the label recovery experiment.',
       'Factors certified by the recovery estimates','A table with two surviving starts',
       'Exact local prices and the bounds for unrestricted shared tables.'],
    'contexts':['How the two layers propagate a collision.','Codes in each choice class',
       'Endpoint estimates for the strict spectrum','A choice tree and its induced conflict graph.',
       'Finite search over rooted trees','Words, base rows and offsets','Counts in the combined tables',
       'Rows used in the explicit constructions','Budgets for independent tests'],
    'surplus':['Three prices measured on the same prime system.',
       'The sequential experiment','Probes and permitted observations','Costs at fixed retention',
       'A common update merges three inputs of $R$ while preserving injectivity on $E$ for $m=4$.',
       'Gates and bit tests for a pair of choices.','Finite checks of the constructions'],
    'wires':['Strict codes for zero, two and six installed links. Solid edges indicate installed links.',
       'Selected events of the prime system. Arrows generate causality and dashed lines give conflict.',
       'Write inputs in addition to the gate and selection phase',
       'Three retained images and the two loads assigned to each.',
       'Payloads for start $i$ in the strict implementation',
       'The convex program for six missing links.',
       'First exact retention with one marker bit','The tradeoff with unit link prices',
       'The two probe interfaces','Write views for the raw flag experiments',
       'The three histories meeting at one code before selection.',
       'Information in the final queried pair','Reproduction and formal verification'],
}

def roman(i):
    out=''
    for k,sym in ((10,'X'),(9,'IX'),(5,'V'),(4,'IV'),(1,'I')):
        out+=(i//k)*sym
        i%=k
    return out


def sections(s):
    return re.sub(r'\d+',lambda m:roman(int(m.group())),s.group())


def prepare(name):
    src=(PAPER/(name+'.tex')).read_text(encoding='utf8')
    macros='\n'.join(x for x in src.splitlines() if x.startswith(r'\newcommand'))
    title=TITLES[name]
    if name=='surplus':
        title=title.replace('? Two',r'?\\Two')
    if name=='main':
        title+=r'\\{\Large Clocks, Conditional Laws and a Reduction to Shared Indices}'
        a,body=src.split(r'\textbf{Abstract.}',1)[1].split(r'\section',1)
        a=a.strip()
        body=r'\section'+body.split(r'\end{document}')[0]
    else:
        a=re.search(r'^\\opening\{(.*)\}$',src,re.M).group(1)
        body=src.split(r'\opening{'+a+'}',1)[1].split(r'\rights')[0]
    body=body.replace(r'\linespread{1}\selectfont','').replace(r'\newpage','')
    body=re.sub(r'^\\head\{\d+\.\s*',lambda _:r'\section{',body,flags=re.M)
    before,refs=body.split(r'\begin{thebibliography}',1)
    before=re.sub(r'(?i)\bsections?[ ~]\d+(?:(?:--| and |, )\d+)*',sections,before)
    body=before+r'\begin{thebibliography}'+refs
    body=re.sub(r'\n{3,}','\n\n',body.strip())
    body=custom(name,body)
    ids=iter(enumerate(CAPTIONS[name]))
    def replace(m):
        i,caption=next(ids)
        return float_block(name,i,caption,m.group(1))
    body=re.sub(r'\\begin\{center\}(.*?)\\end\{center\}',replace,body,flags=re.S)
    if next(ids,None) is not None:raise ValueError('Unmatched caption')
    template=(HERE/'format.tex.in').read_text(encoding='utf8')
    for k,v in [('TITLE',title),('META',TITLES[name]),('ABSTRACT',a),('KEYWORDS',KEYWORDS[name]),
                ('MACROS',macros),('BODY',body)]:
        template=template.replace('@'+k+'@',v)
    assert len(re.findall(r'\\bibitem',src))==len(re.findall(r'\\bibitem',template))
    assert src.count(r'\begin{proof}')==template.count(r'\begin{proof}')
    return template.rstrip()+'\n'


def float_block(name,i,caption,data):
    data,caption=artwork(name,i,data,caption)
    pic=r'\begin{tikzpicture}' in data
    kind='figure' if pic else 'table'
    label=f'{kind}:{name}{i}'
    cap=r'\caption{'+caption+r'}\label{'+label+'}'
    if pic:
        data=data[:data.index(r'\end{tikzpicture}')+len(r'\end{tikzpicture}')]
    data=data.strip()
    wide=(name,i) in WIDE
    if wide:kind+='*'
    data=data.replace(r'\footnotesize','').replace(r'\small','') if not pic else data
    dim=r'\textwidth' if wide else r'\columnwidth'
    return '\n'.join(x for x in (
        r'\begin{'+kind+'}[!'+('t' if wide else 'htbp')+']',
        r'\centering',cap if not pic else '',
        r'\footnotesize\setlength{\tabcolsep}{3pt}' if not pic else '',
        r'\begin{adjustbox}{max width='+dim+'}',
        data,r'\end{adjustbox}',cap if pic else '',
        r'\end{'+kind+'}') if x)


WIDE={('wires',12)}


def typeset(name,path):
    for _ in range(2):
        cp=run(['pdflatex','-interaction=nonstopmode','-halt-on-error','-file-line-error',name+'.tex'],
               cwd=path,stdout=PIPE,stderr=STDOUT)
        if cp.returncode:raise RuntimeError(cp.stdout.decode('utf8','replace')[-1550:])
    log=(path/(name+'.log')).read_text(encoding='utf8',errors='replace')
    return [s for s in log.splitlines() if any(t in s for t in
       ('Overfull','Warning:','Missing character:', 'destination with the same identifier'))]


def put(path,b):
    if not path.is_file() or path.read_bytes()!=b:path.write_bytes(b)


def build(name,write=False,preview=False):
    src=prepare(name)
    with TemporaryDirectory() as d:
        path=Path(d)
        (path/(name+'.tex')).write_bytes(src.encode('utf8'))
        (path/'LICENSE').write_bytes((ROOT/'LICENSE').read_bytes())
        issues=typeset(name,path)
        if issues:
            lines=src.splitlines()
            for s in issues:
                match=re.search(r'lines? (\d+)',s)
                print(name,s,(lines[int(match.group(1))-1][:90] if match else ''))
            if not preview:raise RuntimeError('Check diagnostics before delivery')
        pdf=(path/(name+'.pdf')).read_bytes()
        target=(HERE/'preview' if preview else HERE)
        target.mkdir(exist_ok=True)
        for ext,b in (('tex',src.encode('utf8')),('pdf',pdf)):
            file=target/(name+'.'+ext)
            if write or preview:put(file,b)
            elif not file.is_file() or file.read_bytes()!=b:raise RuntimeError(f'Please rebuild {name}.{ext}')
        print(name,len(pdf),'bytes',sha256(pdf).hexdigest(),flush=True)



def package(write):
    from io import BytesIO
    data={'LICENSE':(ROOT/'LICENSE').read_bytes()}
    index=[
        'Guarded event systems and the memory of concurrency',
        'Research drafts in IEEEtran conference format.',
        'These papers have not been accepted or endorsed by IEEE.',
        'Y.jinyu',
        'LZU Async lab',
        '',
        'With a full TeX Live installation and LICENSE in this directory,',
        'run pdflatex main.tex twice. Replace main with any stem below.',
        'The figures and the bibliography are embedded in each TeX file.',
        '',
    ]
    for i,(name,title) in enumerate(TITLES.items()):
        index.append(f'{roman(i) or "Overview":<9} {name:10} {title}')
        for ext in ('tex','pdf'):
            file=HERE/(name+'.'+ext)
            data[file.name]=file.read_bytes()
    data['README.txt']=('\n'.join(index)+'\n').encode()
    data['SHA256SUMS']=(''.join(sha256(b).hexdigest()+'  '+fn+'\n' for fn,b in data.items())).encode()
    buf=BytesIO()
    with ZipFile(buf,'w') as out:
        for fn,b in data.items():
            entry=ZipInfo(fn,(2026,12,22,0,0,0))
            entry.create_system=3
            entry.external_attr=0o100644 << 16
            out.writestr(entry,b,compress_type=ZIP_DEFLATED,compresslevel=9)
    file=HERE/'event-structures-ieee.zip'
    if write:put(file,buf.getvalue())
    with ZipFile(file) as saved:
        assert saved.testzip() is None
        assert saved.namelist()==list(data)
        for fn,b in data.items():
            if saved.read(fn)!=b:raise RuntimeError('Stale ZIP member '+fn)
    print(file.name,len(data),'entries',sha256(file.read_bytes()).hexdigest())


def cli():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('names',nargs='*')
    ap.add_argument('--write',action='store_true',help='rebuild tracked output')
    ap.add_argument('--preview',action='store_true',help='write diagnostic previews to the preview directory')
    ns=ap.parse_args()
    if ns.names and any(n not in TITLES for n in ns.names):ap.error('Unknown article stem')
    if ns.preview and ns.write:ap.error('Choose one output mode')
    for name in (ns.names or TITLES):build(name,ns.write,ns.preview)
    if not ns.preview and not ns.names:package(ns.write)


if __name__=='__main__':cli()
