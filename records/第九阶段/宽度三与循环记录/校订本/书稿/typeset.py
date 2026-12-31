"""《分析事件结构》B5 课本和 A4 活页。用 ReportLab 绘制。"""
from catalog import *
from art import *
from reportlab.pdfgen import canvas
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.lib.colors import HexColor
from reportlab.lib.units import mm
from functools import lru_cache
from itertools import groupby
import math,sys,json,collections
W=176*mm;H=250*mm;MX=(W-410)/2;CW=410
LOG=[];ISSUES=[];MISSING=set();FACES={}
FONTPATH=Path(os.environ.get('AES_CACHE',TMP/'fonts'))
for nick in ['Text','Head','Sans']:
    ft=TTFont(nick,str(FONTPATH/(nick+'.ttf')),validate=0)
    FACES[nick]=ft.face.charWidths
    pm.registerFont(ft)
@lru_cache(None)
def color(hex): return HexColor(hex)
@lru_cache(None)
def width(s,f='Sans',size=12):
    unseen=[c for c in s if ord(c) not in FACES[f] and c not in '\t\n\r']
    if unseen: MISSING.update(((f,c) for c in unseen))
    return pm.stringWidth(s,f,size)
def printtext(c,x,y,s,size=12,ink=INK,f='Sans',align='left'):
    s=str(s);w=width(s,f,size)
    if align=='center':x-=w/2
    elif align=='right':x-=w
    c.setFillColor(color(ink)); c.setFont(f,size)
    c.drawString(x,c._pagesize[1]-y-size*.355,s)
    if x<-.25 or x+w>c._pagesize[0]+.25 or y-size*.4<0 or y+size*.4>c._pagesize[1]:
        ISSUES.append(('offpage',c.getPageNumber(),s,round(x,2),round(y,2)))
    return w
def fillstroke(c,fc,stroke,sw):
    if fc:c.setFillColor(color(fc))
    if stroke:c.setStrokeColor(color(stroke));c.setLineWidth(sw)
    return dict(stroke=int(bool(stroke)),fill=int(bool(fc)))
def rect(c,x,y,w,h,fc=None,b=None,r=4,sw=1):
    args=fillstroke(c,fc,b,sw)
    c.roundRect(x,c._pagesize[1]-y-h,w,h,r,**args)
def line(c,x,y,u,v,b=LINE,sw=.7,dash=None):
    a=c._pagesize[1]; c.setStrokeColor(color(b));c.setLineWidth(sw)
    if dash:c.setDash(dash)
    c.line(x,a-y,u,a-v)
    if dash:c.setDash()
def dot(c,x,y,r=3,fc=INK,b=None,sw=1):
    c.circle(x,c._pagesize[1]-y,r,**fillstroke(c,fc,b,sw))
def draw(c,d,x=0,y=0,scale=1):
    c.saveState();a=c._pagesize[1]
    c.translate(x,(1-scale)*a-y);c.scale(scale,scale);c.setLineCap(1);c.setLineJoin(1)
    for k,*v in d.actions:
        if k=='line':line(c,*v)
        if k=='dot':dot(c,*v)
        if k=='rect':rect(c,*v)
        if k=='text':
            u,b,t,sz,col,f,al=v
            w=width(t,f,sz)
            left=u-(w/2 if al=='center' else w if al=='right' else 0)
            if left<-.1 or left+w>d.w+.1 or b<sz*.38 or b>d.h-sz*.38:
                ISSUES.append(('figure-edge',c.getPageNumber(),t,round(left,1),round(left+w,1),d.w,b,d.h))
            c.setFont(f,sz);c.setFillColor(color(col));c.drawString(left,a-b-.355*sz,t)
        if k=='poly':
            ps,fc,b,sw=v;pth=c.beginPath();pth.moveTo(ps[0][0],a-ps[0][1])
            for u,q in ps[1:]: pth.lineTo(u,a-q)
            pth.close();c.drawPath(pth,**fillstroke(c,fc,b,sw))
    c.restoreState()
def link(c,k,x,y,w,h):
    if k in KEYS and not getattr(c,'loose',False):
        a=c._pagesize[1];c.linkRect('',key(k),Rect=(x,a-y-h,x+w,a-y),relative=0,thickness=0)
def urllink(c,url,x,y,w,h):
    a=c._pagesize[1];c.linkURL(url,(x,a-y-h,x+w,a-y),relative=0,thickness=0)
def ref(c,k,x,y,name,s=10,col=TEAL,al='left'):
    tw=printtext(c,x,y,name,s,col,'Sans',al)
    link(c,k,x-tw*({'center':.5,'left':0,'right':1}[al])-2,y-s*.8,tw+4,s*1.6)
NEVER_FIRST='，。！？、）】》」』；：…〕”’％°,.!?%)}]〉～→×÷+=≥≤'
NEVER_LAST='（【《「『〔“‘({[〈'
TOKEN=re.compile(r"\*\*.+?\*\*|\[\[.+?\]\]|[0-9a-zA-Zµα-ωΑ-Ω]+(?:[./_’'\-:][0-9a-zA-Zµα-ωΑ-Ω]+)*[%²]?|[^\n]")
def wrap(s,w,size,f='Text',ink=INK,accent=TEAL):
    words=[]
    for m in TOKEN.finditer(s):
        v=m[0];linky='';ff=f;co=ink
        if v.startswith('**'):
            v=v[2:-2];ff='Head';co=accent
            for k in TOKEN.findall(v): words.append((k,ff,co,linky,width(k,ff,size)))
            continue
        if v.startswith('[['):
            linky=v[2:-2];v=flat(v);ff='Sans';co=accent
        tw=width(v,ff,size)
        if tw>w:
            for ch in v:words.append((ch,ff,co,linky,width(ch,ff,size)))
        else:words.append((v,ff,co,linky,tw))
    lines=[];row=[];count=0.0
    for a in words:
        if row and count+a[-1]>w+.02:
            tail=[]
            while len(row)>1 and (row[-1][0][-1] in NEVER_LAST or (tail[0][0][0] if tail else a[0][0]) in NEVER_FIRST):
                tail.insert(0,row.pop())
            while row and row[-1][0]==' ': row.pop()
            lines.append(row)
            row=tail;count=sum(t[-1] for t in row)
        if not row and a[0]==' ': continue
        row.append(a);count+=a[-1]
    if row: lines.append(row)
    if len(lines)>1 and f=='Text' and w>=220:
        # Avoid a single glyph or a lone stop at the head of a new line.
        before,last=lines[-2:]
        while (sum(a[-1] for a in last)<size*3.2 or last[0][0][0] in NEVER_FIRST) and len(before)>6:
            last.insert(0,before.pop())
        while len(before)>2 and (before[-1][0][-1] in NEVER_LAST or before[-1][0]==' '):
            item=before.pop()
            if item[0]!=' ':last.insert(0,item)
    return lines
def paint(c,x,y,rows,size,lh,w,align='left',justify=True):
    for j,row in enumerate(rows):
        sw=sum(t[-1] for t in row)
        if sw>w+0.3:ISSUES.append(('wide',c.getPageNumber(),''.join(t[0] for t in row),round(sw-w,1)))
        u=x+(w-sw)*({'left':0,'center':.5,'right':1}[align]);v=y+lh*(j+.5)
        space=(w-sw)/max(1,len(row)-1) if justify and j<len(rows)-1 and sw>w*.91 else 0
        # Merge runs where possible for clean copy/paste and search.
        if space and align=='left' and .1<space<1.1:
            for t,ff,col,dest,tw in row:
                printtext(c,u,v,t,size,col,ff)
                if dest:link(c,dest,u,v-lh/2,tw,lh)
                u+=tw+space
        else:
            for (ff,col,dest),run in groupby(row,lambda a:a[1:4]):
                s=''.join(t[0] for t in run)
                tw=printtext(c,u,v,s,size,col,ff)
                if dest:link(c,dest,u,v-lh/2,tw,lh)
                u+=tw
    return len(rows)*lh
def para(c,x,y,t,w,sz,lh,ff='Text',co=INK,ac=TEAL,al='left',ju=True):
    rows=wrap(t,w,sz,ff,co,ac)
    if c:paint(c,x,y,rows,sz,lh,w,al,ju)
    return len(rows)*lh
def badge(c,x,y,txt,col=TEAL,tint=PALE,s=10,w=0,h=20):
    w=w or width(txt,'Head',s)+17
    rect(c,x,y-h/2,w,h,tint,None,4);printtext(c,x+w/2,y,txt,s,col,'Head','center')
    return w
def table(c,x,y,w,weights,cells,fs,ac,ti,density=1):
    widths=[w*t/sum(weights) for t in weights]
    heights=[];rows=[];sz=min(11.55,fs*.91);lh=sz*1.43*density
    for j,row in enumerate(cells):
        text=[wrap(t,wd-14,sz,'Sans' if j else 'Head',INK if j else WHITE,ac if j else WHITE) for t,wd in zip(row,widths)]
        rows.append(text);heights.append(max(len(rr) for rr in text)*lh+9*density)
    if c:
        for j,row in enumerate(rows):
            h=heights[j]
            rect(c,x,y,w,h,[WHITE,GRAY][j%2] if j else ac,None,0)
            u=x
            for k,(cell,wd) in enumerate(zip(row,widths)):
                shortcells=max(len(z[k]) for z in cells)<=8
                al='center' if shortcells else 'left'
                paint(c,u+7,y+(h-len(cell)*lh)/2,cell,sz,lh,wd-14,al,False)
                u+=wd
                if k<len(row)-1:line(c,u,y+3,u,y+h-3,LINE if j else WHITE,.42)
            y+=h
        line(c,x,y,x+w,y,ac,.75)
    return sum(heights)
def block(c,b,x,y,w,fs,scale,ac,ti,density=1,write=0):
    kind,*args=b
    lh=fs*1.64*density
    if kind=='p':return para(c,x,y,args[0],w,fs,lh,'Text',INK,ac)
    if kind=='note':return para(c,x,y,args[0],w,fs*.86,lh*.87,'Sans',DIM,ac)
    if kind=='h':
        if c:printtext(c,x,y+lh*.52,args[0],fs*1.10,ac,'Head')
        return lh*1.05
    if kind=='fig':
        d=fig(args[0]);z=scale*min(1,w/d.w)
        if c:draw(c,d,x+(w-d.w*z)/2,y,z)
        return d.h*z
    if kind=='eq':
        s=min(fs*1.04,(w-17)/width(args[0],'Head',1))
        ht=s+20*density
        if c:
            rect(c,x,y,w,ht,GRAY,None,4)
            printtext(c,x+w/2,y+ht/2,args[0],s,INK,'Head','center')
            if s<10:ISSUES.append(('small equation',c.getPageNumber(),args[0],s))
        return ht
    if kind=='box':
        tag,txt=args
        sw=width(tag,'Head',fs*.91)+24
        sz=fs*.942;hd=sz*1.59*density
        rows=wrap(txt,w-sw-17,sz,'Sans',INK,ac)
        h=len(rows)*hd+17*density
        warm=tag in ['易错处','想一想','动手','先猜','试一试','跟着做','停一下','再试一次','检查']
        if c:
            rect(c,x,y,w,h,MILK if warm else ti,None,5)
            printtext(c,x+11,y+8.5*density+hd/2,tag,fs*.91,OCH if warm else ac,'Head')
            paint(c,x+sw,y+8.5*density,rows,sz,hd,w-sw-17)
        return h
    if kind=='tab':return table(c,x,y,w,*args,fs,ac,ti,density)
    if kind in ('q','sol'):
        n,txt=args
        lh=fs*density*(1.58 if kind=='q' else 1.57)
        if c:
            dot(c,x+9.2,y+lh/2,8.6,ac if kind=='q' else ti)
            printtext(c,x+9.2,y+lh/2,n,10,WHITE if kind=='q' else ac,'Head','center')
        h=para(c,x+25,y,txt,w-25,fs,lh,'Text',INK,ac)
        if write>0 and c:
            for i in range(write):line(c,x+25,y+h+18+i*24,x+w,y+h+18+i*24,LINE,.65)
        return h+24*write
    if kind=='hint':
        return para(c,x,y,'**提示**　'+args[0],w,fs*.9,lh*.87,'Sans',DIM,OCH)
    if kind=='solhead':
        j,title=args
        if c:
            wid=badge(c,x,y+12,short(j),ac,ti,10)
            printtext(c,x+wid+8,y+12,title,fs*1.07,INK,'Head')
            ref(c,xref(j),x+w,y+12,'回到 '+str(serial(xref(j)))+' 页',9.7,ac,'right')
        return 25
    if kind=='url':
        title,url=args
        ht=para(c,x,y,title,w,fs*.96,lh*.95,'Sans',ac,ac)
        if c:urllink(c,url,x,y,w,ht)
        return ht
    raise ValueError(b)
def bodylayout(c,p,x=MX,y=92,w=CW,bottom=H-57):
    u=p.unit or 1; ac=UNIT[u-1];ti=TINT[u-1];bs=p.blocks
    isans=p.kind=='answer'; istest=p.kind=='test'
    basis=12.0 if isans else 12.6
    def measure(fs,scale,dy,gap):
        yy=0;hz=[]
        for i,b in enumerate(bs):
            pre=0 if i==0 else ((.55 if bs[i-1][0]=='h' else (1.25 if b[0] in ['h','solhead'] else 1))*gap)
            h=block(None,b,x,0,w,fs,scale,ac,ti,dy)
            hz.append([pre,h]); yy+=pre+h
        return yy,hz
    avail=bottom-y
    candidates=[(basis,1,1,10),(basis,1,1,7.5),(basis,.95,.98,7),(basis-.3,.94,.97,6.8),(basis-.5,.94,.95,6.3),(basis-.7,.91,.93,5.8),(basis-.9,.88,.92,5.3),(basis-1.1,.85,.92,5.3),(basis-1.3,.82,.91,4.8)]
    for fs,z,dy,gap in candidates:
        used,hz=measure(fs,z,dy,gap)
        if used<=avail:break
    if used>avail+.15:ISSUES.append(('overflow',p.key,round(used-avail,1)))
    if used<avail*.87 and not (isans or istest):
        for f1,y1 in [(13.15,1.04),(12.9,1.02),(12.6,1.025)]:
            h2,hh=measure(f1,1,y1,11)
            if h2<avail:
                fs,z,dy,gap=f1,1,y1,11;used,hz=h2,hh;break
    extra=max(0,avail-used)
    ruled=[0,0,0]
    if istest:
        for idx in [0,1,2,2,1,0,2,1,0]:
            if extra>=38:
                ruled[idx]+=1;extra-=24
    add=min(8,extra/max(1,len(bs)-1))
    q=0
    for i,(b,(pre,hh)) in enumerate(zip(bs,hz)):
        y+=pre+(add if i else 0)
        write=0
        if b[0]=='q':write=ruled[q];q+=1
        h=block(c,b,x,y,w,fs,z,ac,ti,dy,write)
        y+=h
    LOG.append(dict(n=p.no,id=p.key,title=p.title,kind=p.kind,chars=sum(len(str(t)) for t in bs),pt=round(fs,2),white=round(bottom-y,1),density=dy,scale=z))
def header(c,p):
    u=p.unit;ac=UNIT[u-1] if u else TEAL;ti=TINT[u-1] if u else PALE
    x=MX;r=W-x
    if p.kind=='answer':
        top='解题过程';sub='核对做法';title='第 '+str(p.lesson)+'、'+str(p.lesson+1)+' 课'
    elif p.lesson:
        top=unitname(u)+'   /   '+unitlabel(u);sub=short(p.lesson)+'   '+CHAPTERS[p.lesson][0].title;title=p.title
        if p.kind=='open':sub='上课了'
        if p.kind=='test':sub=short(p.lesson)+'   自己试一试'
    elif serial('nstart')<=p.no<serial('end'):
        top='研究补课   /   从行为读回接法';sub=('一格能做什么' if p.no<serial('nthree') else '从码数看接线' if p.no<serial('ndata') else '交走一份数据' if p.no<serial('ndesk') else '五路怎样组合' if p.no<serial('nswap') else '重排与长期成本' if p.no<serial('ntest') else '核对自己的解法');title=p.title
    elif serial('mslip')<=p.no<serial('end'):
        top='研究补课   /   把设计交给别人';sub='从一笔到一批' if p.no<serial('mteam') else '两人合答一道题' if p.no<serial('mbudget') else '交付前怎样选' if p.no<serial('moverlap') else '选读　两张表叠起来';title=p.title
    elif serial('vspace')<=p.no<serial('end'):
        top='研究补课   /   第 21–23 课';sub='量一段空白' if p.no<serial('vearly') else '最晚何时能答' if p.no<serial('vmatch') else '把两个台架对齐';title=p.title
    elif p.key.startswith('j') and p.no>=serial('jtable'): 
        top='研究补课   /   '+('第 21–23 课' if p.key=='jtime' else '第 15、16 课');sub='一张表里的分离' if p.no<serial('jlogs') else '三张纸带里的次序' if p.no<serial('jpairs') else '从先后到时间';title=p.title
    else:top=BOOK;sub='读前准备' if p.no<=5 else '查阅';title=p.title
    printtext(c,x,31,top,10.1,ac,'Head')
    printtext(c,r,31,sub,9.9,DIM,'Sans','right')
    line(c,x,43,r,43,LINE,.7)
    left=x
    if p.kind=='open':
        left+=badge(c,x,68,'第 '+str(p.lesson)+' 课',WHITE,ac,11,0,25)+10
    elif p.kind=='test':left+=badge(c,x,68,'练习 '+str(p.lesson),WHITE,ac,11,0,25)+10
    if p.kind=='answer':left+=badge(c,x,68,'详解',WHITE,ac,11,0,25)+10
    size=min(21,(r-left)/width(title,'Head',1))
    if size<16:ISSUES.append(('smalltitle',p.no,title,size))
    printtext(c,left,68,title,size,INK,'Head')
    footer(c,p)
def footer(c,p):
    u=p.unit or 1;ac=UNIT[u-1];x=MX;r=W-x
    y=H-31
    line(c,x,y-14,r,y-14,LINE,.65)
    supplement=serial('jtable')<=p.no<serial('end')
    ref(c,'toc1' if u<=3 and not supplement else 'toc2',x,y,'目录',10,ac)
    if p.kind=='answer':printtext(c,x+49,y,'按题号找到自己的做法',9.5,DIM)
    elif p.lesson:
        cur=CHAPTERS[p.lesson]
        for i,t in enumerate(cur):
            dot(c,x+53+i*11,y,3 if p.key==t.key else 2,ac if p.key==t.key else LINE)
            link(c,t.key,x+48+i*11,y-7,10,14)
        if p.kind=='test':ref(c,aref(p.lesson),x+58+11*len(cur),y,f'看解答  /  {serial(aref(p.lesson))} 页',10,ac)
        else:ref(c,xref(p.lesson),x+58+11*len(cur),y,'练习',9.6,DIM)
    elif supplement and p.no>=serial('nstart'):
        for i,(k,t)in enumerate([('npress','响铃'),('nthree','分组'),('ndata','带数'),('nconstruct','备卡'),('ntest','练习'),('nanswer','解答')]):ref(c,k,x+46+i*50,y,t,9.6,ac)
    elif supplement and p.no>=serial('mslip'):
        for i,(k,t)in enumerate([('mslip','留标志'),('mjudge','配卡'),('mteam','传信'),('mbox','选方案'),('mtest','练习'),('manswer','解答')]):ref(c,k,x+46+i*50,y,t,9.6,ac)
    elif supplement and p.no>=serial('vspace'):
        for i,(key,word)in enumerate([('vspace','量空白'),('vclock','看时刻'),('vprice','算位数'),('vmatch','做对照'),('vtest','练习'),('vanswer','解答')]):ref(c,key,x+46+i*50,y,word,9.6,ac)
    elif supplement:
        ref(c,'jtable',x+47,y,'查表',9.6,ac);ref(c,'jlogs',x+90,y,'纸带',9.6,ac);ref(c,'jtest',x+133,y,'练习',9.6,ac);ref(c,'janswer',x+176,y,'解答',9.6,ac)
    else:printtext(c,x+46,y,'分析事件结构',9.7,DIM)
    printtext(c,r,y,p.no,12.2,ac,'Head','right')
def contents(c,p):
    page=int(p.key[-1]);x=MX;r=x+CW
    printtext(c,x,42,'目录',23,INK,'Head')
    printtext(c,r,43,'第一至三单元' if page==1 else '第四至六单元',11,TEAL,'Sans','right')
    line(c,x,63,r,63,LINE)
    y=90
    for u in range(page*3-2,page*3+1):
        ac=UNIT[u-1];ti=TINT[u-1]
        badge(c,x,y,unitname(u),WHITE,ac,11,h=24)
        printtext(c,x+76,y,unitlabel(u),14,ac,'Head')
        printtext(c,r,y,'课文    /    练习',9.6,DIM,'Sans','right')
        y+=30
        for n in range(u*4-3,u*4+1):
            if n in CHAPTERS:
                tg=lref(n);ex=xref(n)
                printtext(c,x+6,y,f'{n:02d}',10.8,ac,'Head')
                printtext(c,x+36,y,CHAPTERS[n][0].title,12.7,INK,'Sans')
                link(c,tg,x,y-11,340,22)
                ref(c,tg,r-55,y,str(serial(tg)),11.5,ac,'center')
                ref(c,ex,r-12,y,str(serial(ex)),11.5,ac,'center')
                line(c,x+36,y+12,r,y+12,LINE,.46,[1.7,2.7])
            y+=26
        y+=30
    rect(c,x,569,CW,76,GRAY,None,5)
    entries=[('guide','读法'),('desk','卡片'),('language','符号'),('index','词语表'),('toc2','下页目录')] if page==1 else [('ans01','详解'),('exam','结业题'),('rounding','证明'),('sources','资料'),('toc1','上页目录')]
    for i,(k,t) in enumerate(entries):
        if k in KEYS:ref(c,k,x+12+78*i,590,t+'  '+str(serial(k)),10.6,TEAL)
    if page==1:printtext(c,x+14,621,'点课名读正文。右边两列数字分别通向第一面课文和本课练习。',10.4,DIM)
    else:
        for i,(k,t) in enumerate([('jtable','补课  200'),('jlogs','纸带  205'),('vspace','一皮秒  220'),('mslip','交付  245'),('nstart','合流  277')]):ref(c,k,x+12+i*78,621,t,10.4,TEAL)
    footer(c,p)
def save(c,filename):
    from pypdf import PdfWriter,PdfReader
    c.save()
    writer=PdfWriter(clone_from=filename)
    writer.add_metadata({'/CreationDate':'D:20261230','/ModDate':'D:20261230','/Creator':'分析事件结构 · 研究校订版','/Keywords':'事件结构, 并发, 守护, 渐近谱, FIFO, WaitMerge, 异步电路'})
    writer.add_attachment('LICENSE.txt',(SRC/'LICENSE').read_bytes())
    tmp=filename.with_suffix('.tmp')
    with open(tmp,'wb') as h:writer.write(h)
    tmp.replace(filename)
def make():
    file=OUT/'pdf'/(BOOK+'.pdf')
    c=canvas.Canvas(str(file),pagesize=(W,H),pageCompression=1,invariant=1,lang='zh-CN')
    c.setTitle(BOOK);c.setSubject('从三张卡片到异步电路的入门课');c.setAuthor(AUTHOR+' · '+LAB)
    c.setCreator('分析事件结构')
    for p in PAGES:
        c.bookmarkPage(p.key)
        if p.kind=='cover':
            c.addOutlineEntry(BOOK,p.key,0)
            cover(c)
        elif p.kind=='toc':
            c.addOutlineEntry('目录 · '+('上' if p.key=='toc1' else '下'),p.key,0);contents(c,p)
        else:
            if p.kind=='open':
                if (p.lesson-1)%4==0:
                    c.addOutlineEntry(unitname(p.unit)+'  '+unitlabel(p.unit),p.key,0)
                c.addOutlineEntry(short(p.lesson)+'  '+p.title,p.key,1)
            elif p.kind=='test':c.addOutlineEntry('练习 '+str(p.lesson),p.key,2)
            elif p.kind=='answer':
                if p.lesson==1:c.addOutlineEntry('解题过程',p.key,0)
                c.addOutlineEntry(p.title,p.key,1)
            elif p.kind=='back':c.addOutlineEntry(p.title,p.key,0)
            header(c,p);bodylayout(c,p)
        c.showPage()
    save(c,file)
    print('Book',len(PAGES),'pages,',len(CHAPTERS),'lessons,',file.stat().st_size,'bytes')
def cover(c):
    from poster import jacket
    draw(c,jacket(W,H))
    link(c,'guide',0,0,W,H)
def stats():
    (TMP/'layout.json').write_text(json.dumps(dict(log=LOG,issues=ISSUES,missing=sorted(MISSING)),ensure_ascii=False,indent=1),encoding='utf8')
    print('Issues:',len(ISSUES),ISSUES[:12],'Missing:',sorted(MISSING))
    print('Large gaps or tight pages:',[(t['id'],t['pt'],t['white']) for t in LOG if t['white']>63 or t['pt']<11.25][:42])
if __name__=='__main__':
    make()
    stats()
