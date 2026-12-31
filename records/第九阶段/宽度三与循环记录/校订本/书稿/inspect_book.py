"""对成书做分页、字形、导航、打印和来源链接检查。需 PyMuPDF、Pillow 和 Poppler。"""
import fitz,sys,subprocess,shutil,json,re,math
from collections import Counter
from pathlib import Path
from PIL import Image,ImageDraw,ImageFont
from catalog import *
def strip(s):
    return re.sub(r'\s+','',s)
def check(file,expected,book,label):
    d=fitz.open(file);err=[]
    links=0;ext=[];links_at={};number_by_id={p.xref:p.number+1 for p in d}
    assert len(d)==expected
    assert d.embfile_get('LICENSE.txt')==(SRC/'LICENSE').read_bytes()
    assert all(1<=r[2]<=len(d) for r in d.get_toc())
    for page in d:
        n=page.number+1;txt=page.get_text()
        expected_title=PAGES[n-1].title if book else (KEYS[xref(n-2)].title if 3<=n<=26 else '')
        if book and PAGES[n-1].kind=='answer':expected_title=f'第 {PAGES[n-1].lesson}、{PAGES[n-1].lesson+1} 课'
        if expected_title and strip(expected_title) not in strip(txt):err.append((n,'title',expected_title))
        for token in ['\ufffd','\x00','□','第 ? 页','[[',']]','**','TBD','TODO','^3','???']:
            if token in txt:err.append((n,'token',token))
        if len(txt.strip())<25:err.append((n,'short',len(txt)))
        for b in page.get_text('blocks'):
            if b[0]<-.3 or b[2]>page.rect.width+.3 or b[1]<-.3 or b[3]>page.rect.height+.3:err.append((n,'extent',b[:4]))
        if n>1 and strip(str(n)) not in strip(txt):err.append((n,'no-folio',txt[-12:]))
        targets=[]
        for a in page.get_links():
            if a['kind']==fitz.LINK_URI:
                ext.append(a['uri'])
                if not a['uri'].startswith('https://'):err.append((n,'external',a['uri']))
                continue
            obj=d.xref_get_key(a['xref'],'Dest')[1]
            dest=re.search(r'\[\s*(\d+)\s+0\s+R',obj)
            if not dest or int(dest[1]) not in number_by_id:err.append((n,'link',str(a)[:150]))
            else:targets.append(number_by_id[int(dest[1])])
            links+=1
        links_at[n]=targets
        if book:
            p=PAGES[n-1]
            want=set()
            if p.kind=='test':want.add(serial(aref(p.lesson)))
            if p.kind in ('body','open','test'):want.update(x.no for x in CHAPTERS[p.lesson])
            for k in re.findall(r'\[\[([a-zA-Z0-9]+)\]\]',str(p.blocks)):want.add(serial(k))
            if p.kind=='toc':
                for j in range(1 if p.key=='toc1' else 13,13 if p.key=='toc1' else 25):want.update([serial(lref(j)),serial(xref(j))])
            if p.key=='toc2':want.update(serial(k)for k in ('jtable','jlogs','vspace','mslip','nstart'))
            if serial('nstart')<=p.no<serial('end'):want.update(serial(k)for k in ('npress','nthree','ndata','nconstruct','ntest','nanswer') if k!=p.key)
            if serial('mslip')<=p.no<serial('nstart'):want.update(serial(k)for k in ('mslip','mjudge','mteam','mbox','mtest','manswer') if k!=p.key)
            if serial('vspace')<=p.no<serial('mslip'):want.update(serial(k)for k in ('vspace','vclock','vprice','vmatch','vtest','vanswer')if k!=p.key)
            if serial('jtable')<=p.no<serial('vspace'):want.update(serial(k)for k in ('jtable','jlogs','jtest','janswer') if k!=p.key)
            if want-set(targets):err.append((n,'missing destinations',sorted(want-set(targets))))
    fonts={r[0] for p in d for r in p.get_fonts()}
    if not all(len(d.extract_font(j)[3]) for j in fonts if '/BaseFont /Helvetica' not in d.xref_object(j)):
        err.append((0,'font','not embedded'))
    result=dict(file=file.name,pages=len(d),internal_links=links,external_links=len(ext),outlines=len(d.get_toc()),issues=err)
    print({**result,'issues':err[:5]},flush=True)
    (TMP/(label+'-check.json')).write_text(json.dumps(result,ensure_ascii=False,indent=1),encoding='utf-8')
    if err:raise RuntimeError('请检查排版和导航，详见 '+label+'-check.json')
    return d
def zoomsheet(d,sub,selection,columns=4,tw=238,th=338):
    f=TMP/sub
    rows=math.ceil(len(selection)/columns); sheet=Image.new('RGB',(columns*(tw+10),rows*(th+25)),'#DBE5E5');dr=ImageDraw.Draw(sheet)
    for i,page in enumerate(selection):
        n=page.number+1;png=f/f'p-{n:0{len(str(len(d)))}d}.png'
        if png.exists():
            im=Image.open(png).convert('RGB')
        else:
            p=page.get_pixmap(matrix=fitz.Matrix(1.2,1.2),alpha=False)
            im=Image.frombytes('RGB',(p.width,p.height),p.samples)
        im.thumbnail((tw,th),Image.Resampling.LANCZOS)
        x=(i%columns)*(tw+10)+5;y=(i//columns)*(th+25)+3
        sheet.paste(im,(x,y))
        dr.text((x+4,y+th+1),str(n)+'   '+(PAGES[n-1].key if sub=='text' else ''),fill='#122C40')
    path=TMP/(sub+'-'+str(selection[0].number+1)+'.png')
    sheet.save(path)
def sheets(d,sub,force=False):
    f=TMP/sub;f.mkdir(exist_ok=True)
    if force and shutil.which('pdftoppm'):
        subprocess.run(['pdftoppm','-scale-to','950','-png',str(d.name),str(f/'p')],check=True)
    group=16
    for start in range(0,len(d),group):
        zoomsheet(d,sub,[d[i] for i in range(start,min(len(d),start+group))])
if __name__=='__main__':
    for f,n,label in [(BOOK,len(PAGES),'text'),('随书练习纸',42,'paper')]:
        d=check(OUT/'pdf'/(f+'.pdf'),n,label=='text',label)
        if '--render' in sys.argv or '--sheets' in sys.argv:sheets(d,label,'--render' in sys.argv)
