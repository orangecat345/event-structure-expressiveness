"""教材矢量插图。同一组线段与文字同时输出 PDF 和 SVG。"""
from math import sqrt,hypot,sin,cos,pi
from html import escape
INK='#17334A'; NAVY='#102F44'; TEAL='#006D6A'; SKY='#245F90'; OCH='#A7491B'; RED='#A54130'
PALE='#E7F4EF'; MILK='#FCF3DF'; BLUE='#ECF3FA'; DIM='#476070'; LINE='#B5CDCA'; GRAY='#F1F5F5'
WHITE='#FFFFFF'; PAPER='#FFFEFA'; GOLD='#F6BA56'; LEAF='#62D1BA'
UNIT=[TEAL,SKY,'#8B4927','#5B528B','#1B6650','#99432D']
TINT=[PALE,BLUE,'#FCF0E6','#F2EFF9','#E8F4EC','#FCEFE9']
class Drawing:
    def __init__(self,h,w=410,alt=''):
        self.w=w;self.h=h;self.alt=alt;self.actions=[]
    def rect(self,x,y,w,h,c=None,b=None,r=5,sw=1):
        self.actions.append(('rect',x,y,w,h,c,b,r,sw))
    def line(self,x1,y1,x2,y2,c=DIM,sw=1.35,dash=None):
        self.actions.append(('line',x1,y1,x2,y2,c,sw,dash))
    def text(self,x,y,s,size=11,c=INK,f='Sans',a='center'):
        self.actions.append(('text',x,y,str(s),size,c,f,a))
    def dot(self,x,y,r=3,c=TEAL,b=None,sw=1):
        self.actions.append(('dot',x,y,r,c,b,sw))
    def poly(self,ps,c=None,b=None,sw=1):
        self.actions.append(('poly',ps,c,b,sw))
    def arrow(self,x,y,u,v,c=TEAL,sw=1.65,n=6,dash=None):
        d=hypot(u-x,v-y)
        a=(u-x)/d;b=(v-y)/d
        self.line(x,y,u-a*n*.75,v-b*n*.75,c,sw,dash)
        self.poly([(u,v),(u-a*n-b*n*.55,v-b*n+a*n*.55),(u-a*n+b*n*.55,v-b*n-a*n*.55)],c)
    def chain(self,ps,c=TEAL,sw=1.6,ar=True,dash=None):
        for i,(x,y) in enumerate(ps[:-1]):
            if ar and i==len(ps)-2:self.arrow(x,y,*ps[i+1],c,sw,dash=dash)
            else:self.line(x,y,*ps[i+1],c,sw,dash)
    def node(self,x,y,t,c=TEAL,fill=WHITE,r=13,sz=12):
        self.dot(x,y,r,fill,c,1.5)
        self.text(x,y,t,sz,c,'Head')
    def lab(self,x,y,t,w=60,h=26,c=TEAL,fill=PALE,sz=11,b=None):
        self.rect(x-w/2,y-h/2,w,h,fill,b,4,1.1)
        self.text(x,y,t,sz,c,'Head')
    def conn(self,a,b,pad=15,end=15,c=TEAL,sw=1.6,dash=None):
        x,y=a;u,v=b;d=hypot(u-x,v-y);p=(u-x)/d;q=(v-y)/d
        self.arrow(x+p*pad,y+q*pad,u-p*end,v-q*end,c,sw,dash=dash)
    def diamond(self,xy,names,labels,pads=(24,24),colors=(TEAL,SKY),sz=11):
        x,y,w,h=xy
        pt=[(x,y),(x+w/2,y-h),(x+w/2,y+h),(x+w,y)]
        for i,(a,b) in enumerate([(0,1),(1,3),(0,2),(2,3)]):
            c=colors[i//2];p,q=pt[a],pt[b]
            self.conn(p,q,pads[0],pads[1],c)
            self.text((p[0]+q[0])/2,(p[1]+q[1])/2+(-10 if i<2 else 11),labels[i],10.5,c,'Head')
        for i,(p,n) in enumerate(zip(pt,names)):
            if n:self.lab(*p,n,w=max(38,len(n)*sz+13),h=24,c=INK,fill=[GRAY,PALE,BLUE,MILK][i],sz=sz,b=LINE)
    def svg(self):
        items=[f'<svg role="img" aria-label="{escape(self.alt)}" viewBox="0 0 {self.w} {self.h}" xmlns="http://www.w3.org/2000/svg" stroke-linecap="round" stroke-linejoin="round">']
        for k,*v in self.actions:
            if k=='rect':
                x,y,w,h,c,b,r,z=v
                body=f'rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}"'
            elif k=='dot':
                x,y,r,c,b,z=v
                body=f'circle cx="{x}" cy="{y}" r="{r}"'
            elif k=='poly':
                pts,c,b,z=v;body='polygon points="'+' '.join(f'{p},{q}' for p,q in pts)+'"'
            elif k=='line':
                x,y,u,q,b,z,dash=v;c=None
                body=f'line x1="{x}" y1="{y}" x2="{u}" y2="{q}"'
                if dash:body+=' stroke-dasharray="'+' '.join(map(str,dash))+'"'
            elif k=='text':
                x,y,s,size,c,f,a=v
                anchor={'left':'start','right':'end','center':'middle'}[a]
                weight={'Text':400,'Sans':500,'Head':700}.get(f,500)
                items.append(f'<text x="{x}" y="{y+size*.36}" fill="{c}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{escape(s)}</text>')
                continue
            items.append(f'<{body} fill="{c or "none"}" stroke="{b or "none"}" stroke-width="{z}"/>')
        return ''.join(items)+'</svg>'
def cup(d,x,y,k=1,c=TEAL):
    d.poly([(x-15*k,y-12*k),(x+15*k,y-12*k),(x+11*k,y+15*k),(x-11*k,y+15*k)],WHITE,c,1.7*k)
    d.poly([(x-11*k,y-2*k),(x+11*k,y-2*k),(x+9*k,y+12*k),(x-9*k,y+12*k)],LEAF)
    d.line(x-17*k,y-12*k,x+17*k,y-12*k,c,2*k)
def check(d,x,y,k=1,c=TEAL):
    d.chain([(x-7*k,y),(x-2*k,y+5*k),(x+8*k,y-6*k)],c,k*2.25,False)
def ticket(d,x,y,k=1,c=TEAL):
    d.rect(x-20*k,y-13*k,40*k,26*k,WHITE,c,3*k,1.6*k)
    d.line(x+10*k,y-12*k,x+10*k,y+12*k,c,1.1*k,[2,3])
    check(d,x-5*k,y,k,c)
def stamp(d,x,y,k=1,c=OCH):
    d.dot(x,y-8*k,8*k,MILK,c,1.7*k)
    d.rect(x-4*k,y-3*k,8*k,10*k,MILK,c,1*k,1.5*k)
    d.rect(x-15*k,y+4*k,30*k,7*k,WHITE,c,1.5*k,1.7*k)
    d.line(x-16*k,y+15*k,x+16*k,y+15*k,c,2.3*k)
def fig(name):
    if name=='cards':
        d=Drawing(119,alt='三张卡分别写着 A 验券、B 备杯和 C 发水。')
        for i,(tag,label,col,bg,pic) in enumerate(zip('ABC',['验券','备杯','发水'],[SKY,TEAL,OCH],[BLUE,PALE,MILK],[ticket,cup,stamp])):
            x=71+i*134
            d.rect(x-59,7,118,108,bg,col,7,1)
            d.text(x-42,24,tag,14,col,'Head');pic(d,x,52,1.12,col)
            d.text(x,93,label,14,col,'Head')
    elif name=='photos':
        d=Drawing(118,alt='小禾从空到 A 再到 AB，小川从空到 B 再到 AB，最后两人都到 ABC。')
        for i,t in enumerate(['出发','第 1 张','第 2 张','第 3 张']):d.text(88+90*i,13,t,10,DIM)
        for i,path in enumerate([['空','A','A B','A B C'],['空','B','A B','A B C']]):
            y=45+i*45;d.text(24,y,['小禾','小川'][i],12,INK,'Head')
            for j,s in enumerate(path):
                x=88+90*j
                if j:d.arrow(x-55,y,x-35,y,DIM,1.1,5)
                c=([SKY,OCH][i] if j==1 else TEAL)
                d.lab(x,y,s,62,30,c,[GRAY,[BLUE,MILK][i],PALE,PALE][j],12)
    elif name=='arrows':
        d=Drawing(132,alt='左图 A 到 B 到 C 多画了 A 到 B。右图 A、B 分别指向 C。')
        for i,title in enumerate(['小川的画法','按旧规修改后']):
            x=205*i;d.rect(x+2,3,201,126,[MILK,PALE][i],None,7)
            d.text(x+102.5,23,title,11,[OCH,TEAL][i],'Head')
        for i,(pts,edges) in enumerate([([(44,77),(102,77),(160,77)],[(0,1),(1,2)]), ([(257,55),(257,104),(360,80)],[(0,2),(1,2)])]):
            for j,(a,b) in enumerate(edges):d.conn(pts[a],pts[b],c=OCH if i+j==0 else TEAL)
            for p,l in zip(pts,'ABC'):d.node(*p,l)
    elif name=='trans':
        d=Drawing(113,alt='A 验券和 B 备杯都指向 C 发水，C 再指向 D 盖章。')
        for x,y,t,c in [(57,29,'A  验券',SKY),(57,84,'B  备杯',SKY),(207,56,'C  发水',TEAL),(355,56,'D  盖章',OCH)]:
            d.lab(x,y,t,90,34,c,WHITE,12,c)
        d.arrow(103,29,161,52);d.arrow(103,84,161,61);d.arrow(253,56,309,56)
    elif name=='fruit':
        d=Drawing(113,alt='拿苹果后可切苹果，拿香蕉后可剥香蕉。两种水果相互冲突。')
        for i,word in enumerate(['苹果','香蕉']):
            y=25+i*63
            d.lab(98,y,'AB'[i]+'  拿'+word,110,31)
            d.arrow(154,y,254,y)
            d.lab(311,y,'CD'[i]+'  '+'切剥'[i]+word,110,31,SKY,BLUE)
        d.line(98,41,98,72,OCH,1.4,[3,3]);d.dot(98,56.5,9,WHITE);d.text(98,56.5,'#',15,OCH,'Head')
        d.text(113,56.5,'只能选一个',10,OCH,'Sans','left')
    else:
        return more(name)
    return d
def more(name):
    if name=='station':
        d=Drawing(155,alt='从空桌分别走 A、B 或 B、A，在两张齐会合，再沿 C 到已发水。')
        d.diamond((33,77,220,58),['空桌','只有 A','只有 B','两张齐'],'ABBA',(32,32))
        d.arrow(278,77,339,77,OCH);d.text(307,64,'C',12,OCH,'Head');d.lab(373,77,'已发水',63,27,OCH,MILK)
        return d
    if name=='forkfuture':
        d=Drawing(116,alt='报到后都可做 C。AB 走到 X，BA 走到 Y。')
        for i,(a,t,z) in enumerate([('AB','X','A 发言'),('BA','Y','B 发言')]):
            y=29+56*i;col=[TEAL,SKY][i];bg=[PALE,BLUE][i]
            d.lab(40,y,a,57,29,col,bg,13)
            d.arrow(69,y,154,y,col);d.text(111,y-12,'C',11,col,'Head')
            d.lab(194,y,'已核对',76,29,col,bg)
            d.arrow(233,y,314,y,col);d.text(276,y-12,t,11,col,'Head')
            d.lab(358,y,z,82,29,col,bg)
        d.line(250,3,250,112,DIM,1,[2,3])
        return d
    if name=='counts':
        d=Drawing(107,alt='开灯有四个顺次填空的位置，选择数依次为四、三、二、一，积是二十四。')
        for i,z in enumerate(['4','3','2','1']):
            x=45+83*i;d.text(x,19,'第 '+str(i+1)+' 步',10.7,DIM)
            d.lab(x,54,z,56,36,TEAL,PALE,16)
            d.text(x+41,54,'×' if i<3 else '=',14,INK)
        d.lab(377,54,'24',53,36,OCH,MILK,16)
        d.text(205,92,'每写一个字母，下一格就少一种选法。',10.8,DIM)
        return d
    if name=='cube':
        d=Drawing(198,alt='从全灭走到一盏、两盏、三盏都亮，各节点的走法依次为一、一、二、六。')
        loc={'空':(33,109),'A':(141,47),'B':(141,109),'C':(141,171),'AB':(263,47),'AC':(263,109),'BC':(263,171),'ABC':(374,109)}
        for i,t in enumerate(['起点','亮一盏','亮两盏','全亮']):d.text([33,141,263,374][i],12,t,10,DIM)
        for a,(x,y) in loc.items():
            for b,(u,v) in loc.items():
                if u-x>80 and u-x<135 and (a=='空' or set(a).issubset(set(b))):
                    d.arrow(x+29,y,u-29,v,SKY if v<y else TEAL,1.25,5)
        for j,(t,(x,y)) in enumerate(loc.items()):
            d.rect(x-29,y-17,58,34,PALE if j<7 else MILK,None,5)
            d.text(x,y-6,t,11,INK,'Head');d.text(x,y+8,str([1,1,1,1,2,2,2,6][j])+' 种',9.8,OCH if j==7 else TEAL)
        return d
    if name=='lamps':
        d=Drawing(105,alt='十六张照片从所有灯都灭排到全亮，每个实心点代表一盏亮灯。')
        for n in range(16):
            x=13+(n%4)*98;y=4+(n//4)*25
            d.rect(x,y,90,21,GRAY,None,3)
            for j in range(4):d.dot(x+15+j*20,y+10.5,4.6,TEAL if n&(8>>j) else WHITE, TEAL if n&(8>>j) else DIM,.85)
        return d
    if name=='coin':
        d=Drawing(120,alt='AB 留下正面，BA 留下反面。两条路的名单都写着 A、B。')
        for i,t in enumerate(['先 A 后 B','先 B 后 A']):
            x=104+i*202;col=[TEAL,SKY][i]
            d.rect(x-96,3,192,114,[PALE,BLUE][i],None,6)
            d.text(x,24,t,11,col,'Head')
            d.lab(x-35,71,'A  B',72,34,col,WHITE,15)
            d.dot(x+47,71,25,GOLD if i==0 else WHITE,col,1.5)
            d.dot(x+47,71,21,None,col,.7)
            d.text(x+47,71,'正反'[i],15,col,'Head')
        return d
    if name=='chairs':
        d=Drawing(130,alt='两人分别可选同一个空座。甲先选后乙被拦住，乙先选后甲被拦住。')
        d.lab(44,65,'空位',66,34)
        for i,who in enumerate(['甲','乙']):
            y=30+70*i
            d.arrow(78,65,155,y)
            d.text(113,y-4+12*i,who+' 坐',10,TEAL,'Head')
            d.lab(200,y,'座位归'+who,86,32,SKY,BLUE)
            d.line(246,y,306,y,OCH,1.5,[3,3]);d.line(307,y-10,307,y+10,OCH,3)
            d.text(354,y,'乙甲'[i]+' 被拦住',11,OCH,'Head')
        return d
    if name=='windows':
        d=Drawing(141,alt='同样是 AB 与 BA 两段历史，第一台机器只见名单，第二台机器另见先到的人。')
        for i,s in enumerate(['历史','甲看到','乙看到']):d.text([54,194,344][i],15,s,11,DIM)
        for i,t in enumerate(['AB','BA']):
            y=53+55*i
            d.lab(54,y,t,81,34,INK,GRAY,14)
            d.arrow(99,y,136,y);d.lab(194,y,'名单 A、B',106,34,TEAL,PALE)
            d.lab(344,y,'名单 A、B',111,45,SKY,BLUE,11)
            d.rect(289,y-22,110,44,BLUE)
            d.text(344,y-8,'名单 A、B',10.8,SKY)
            d.text(344,y+8,'AB'[i]+' 先来',11.2,SKY,'Head')
        return d
    if name=='sets':
        d=Drawing(131,alt='只看名单能完成的任务组成一个小圈，包含在另有一枚硬币能完成的任务之中。')
        d.rect(6,3,398,125,BLUE,SKY,32)
        d.rect(18,15,173,101,PALE,TEAL,27)
        d.text(104,36,'只看名单',11,TEAL,'Head')
        d.text(288,36,'名单加一枚硬币',11,SKY,'Head')
        for x,y,s in [(53,64,'是否到齐'),(53,89,'A 来了吗'),(216,76,'两人齐后，谁先报到')]:
            d.dot(x,y,3,TEAL if x<200 else SKY)
            d.text(x+10,y,s,10.9,INK,'Sans','left')
        return d
    if name=='relay':
        d=Drawing(139,alt='上排二十加四十等于六十秒，下排三十加四十等于七十秒。')
        for i,a in enumerate([20,30]):
            x=32;y=40+i*57;k=4.7
            d.rect(x,y-14,a*k,28,TEAL,None,1);d.rect(x+a*k,y-14,40*k,28,SKY,None,1)
            d.text(x+a*k/2,y,f'{a} 秒',11.3,WHITE,'Head')
            d.text(x+(a+20)*k,y,'40 秒',11.3,WHITE,'Head')
            d.text(x+(a+40)*k+10,y,str(a+40),11.3,INK,'Head','left')
            d.dot(x+a*k,y-14,3.4,GOLD,INK,.8)
        d.line(314,15,314,120,OCH,1.35,[3,3])
        d.text(314,9,'目标 60 秒',10,OCH,'Head')
        d.text(32,128,'圆点表示交棒，虚线表示目标用时。',10,DIM,'Sans','left')
        return d
    if name=='drawers':
        d=Drawing(110,alt='把四个不同时间放进三个抽屉，至少有两张会撞进同一个抽屉。')
        for i,t in enumerate(['10.0','10.1','10.2','10.3']):
            x=57+i*98;d.lab(x,18,t+' 秒',74,25,SKY,BLUE)
            d.arrow(x,31,[75,187,223,335][i],69,TEAL)
        for i,x in enumerate([75,205,335]):
            d.rect(x-58,70,116,34,PALE if i!=1 else MILK,TEAL if i!=1 else OCH,3)
            d.text(x,87,'记号 '+str(i+1),11,TEAL if i!=1 else OCH,'Head')
        return d
    if name=='bags':
        d=Drawing(143,alt='左袋一张红、两张蓝，右袋两张红、一张蓝。每张都标明颜色。')
        for i,s in enumerate(['红蓝蓝','红红蓝']):
            x=103+204*i
            d.rect(x-92,6,184,130,GRAY,None,9)
            d.text(x,26,['左袋','右袋'][i],11,INK,'Head')
            for j,t in enumerate(s):
                u=x+50*(j-1);col=RED if t=='红' else SKY
                d.rect(u-21,50,42,62,WHITE,col,4,1.2)
                d.dot(u,67,6,col);d.text(u,92,t,12,col,'Head')
        return d
    if name=='toss':
        d=Drawing(137,alt='第一次抛币的结果分成两行，第二次的分成两列，四个格子机会相同。')
        d.text(242,12,'第二次',10.7,INK,'Head')
        d.text(33,81,'第一次',10.7,INK,'Head')
        for j,q in enumerate(['正','反']):
            d.text(179+125*j,34,q,11.5,TEAL,'Head');d.text(94,65+j*46,q,11.5,SKY,'Head')
            for i,r in enumerate(['正','反']):d.lab(179+125*i,65+j*46,q+'  '+r+'    1/4',120,41,INK,[PALE,BLUE][j],11)
        return d
    if name=='curtain':
        d=Drawing(155,alt='帘子里可以看 A 和 B 两张卡，帘子外只能读牌，决定是否发水。')
        d.rect(5,6,197,144,PALE);d.rect(208,6,197,144,BLUE)
        d.text(101,27,'帘子内',11,TEAL,'Head');d.text(307,27,'帘子外',11,SKY,'Head')
        for i,(t,pic) in enumerate([('A',ticket),('B',cup)]):
            x=48+i*69;d.rect(x-25,46,52,61,WHITE,TEAL);pic(d,x,69,.8,TEAL);d.text(x,95,t,10.8,TEAL,'Head')
        d.line(205,8,205,148,DIM,2,[5,4]);d.arrow(144,76,179,76);d.lab(205,76,'牌',50,39,OCH,MILK,14,OCH);d.arrow(232,76,270,76,SKY)
        d.lab(330,76,'能发水吗',104,40,SKY,WHITE,12,SKY)
        d.text(100,129,'看桌面，换牌',11,TEAL)
        d.text(307,129,'只看牌，作决定',11,SKY)
        return d
    if name=='bits':
        d=Drawing(111,alt='一位能表示零或一。再加一位后，组合为 00、01、10、11。')
        for j in (0,1):
            x=103+j*204;d.lab(x,20,str(j),59,27,TEAL,PALE,12)
            for k in (0,1):
                u=x+(-47 if k==0 else 47)
                d.arrow(x,36,u,69,SKY)
                d.lab(u,86,str(j)+str(k),71,28,SKY,BLUE,13)
        return d
    if name=='blind':
        d=Drawing(122,alt='旧牌相同，来的都是 B。从空桌出发还没齐，从 A 后出发却已齐。')
        for i,s in enumerate(['空桌','只有 A']):
            y=31+i*60
            d.lab(46,y,s,80,33,INK,GRAY)
            d.lab(157,y,'旧牌　没齐',108,33,SKY,BLUE)
            d.arrow(218,y,298,y);d.text(257,y-12,'听到 B',10,TEAL,'Head')
            d.lab(354,y,['仍写没齐','要写齐了'][i],99,33,[SKY,OCH][i],[BLUE,MILK][i])
        return d
    if name=='star':
        d=Drawing(159,alt='AB 与空、只 A、只 B 都相连，其余三点之间没有线。')
        for y,s in [(25,'空桌'),(79,'只 A'),(133,'只 B')]:
            d.line(105,y,296,79,TEAL,1.6);d.lab(70,y,s,70,31,TEAL,WHITE,12,TEAL)
        d.lab(330,79,'AB',70,34,OCH,MILK,13,OCH)
        d.text(317,116,'可发水',10.5,OCH)
        return d
    if name=='pent':
        d=Drawing(166,alt='五环交替涂色时第 5 点和第 1 点同色。给第 5 点第三色即可。')
        for j,cap in enumerate(['只用两色，首尾撞色','第三色解开了冲突']):
            x=101+207*j;pts=[(x+61*sin(i*2*pi/5),75-61*cos(i*2*pi/5)) for i in range(5)]
            for i in range(5):d.line(*pts[i],*pts[(i+1)%5],OCH if i==4 and j==0 else DIM,3 if i==4 and j==0 else 1.4)
            for i,(u,v) in enumerate(pts):
                col=([TEAL,BLUE,TEAL,BLUE,TEAL if j==0 else GOLD][i])
                d.node(u,v,str(i+1),WHITE if col==TEAL else INK,col,13,11)
            d.text(x,154,cap,10.4,[OCH,TEAL][j],'Head')
        return d
    if name=='treeX':
        d=Drawing(208,alt='从空出发可选 b、d、c。b 直接结束。d 后走 a 再 c。c 后走 ab 或 ba。')
        for i,s in enumerate(['b','d','c']):
            y=[19,73,151][i];d.arrow(57,80,124,y)
            d.text(91,(80+y)/2-11,s,11.7,TEAL,'Head')
            d.lab(147,y,s,42,29,SKY,BLUE,12)
        d.lab(34,80,'空',44,30,INK,GRAY,12)
        d.text(187,19,'结束',10,DIM,'Sans','left')
        for (a,y,b,v,s,lab) in [(168,73,231,73,'a','da'),(289,73,340,73,'c','dac'),(168,151,231,115,'a','ca'),(168,151,231,188,'b','cb'),(289,115,340,115,'b','cab'),(289,188,340,188,'a','cba')]:
            d.arrow(a,y,b,v);d.text((a+b)/2,(y+v)/2+(-12 if v<=y else 12),s,11,TEAL,'Head')
            d.lab(b+29,v,lab,55,26,INK,GRAY if b==231 else MILK,11.7)
        return d
    if name=='splitX':
        d=Drawing(152,alt='c 后为 1。走 ab，经 0 到 1。走 ba，经 1 到 0。')
        d.lab(43,75,'c 后为 1',76,38,INK,GRAY,11.7)
        for i,s in enumerate(['ab','ba']):
            y=33+i*89;col=[TEAL,SKY][i];bg=[PALE,BLUE][i]
            d.arrow(82,75,165,y,col);d.text(119,(75+y)/2-12,s[0],13,col,'Head')
            d.lab(196,y,str(i),58,32,col,bg,14)
            d.arrow(229,y,303,y,col);d.text(267,y-13,s[1],13,col,'Head')
            d.lab(354,y,['cab 得 1','cba 得 0'][i],97,36,col,bg,12,col)
        return d
    if name=='anchors':
        d=Drawing(129,alt='空与 d 各有两个选择，三桌组成八种组合，c 的三项许可全都不同。')
        for i in range(8):
            x=52+(i%4)*102;y=33+i//4*63
            d.rect(x-46,y-26,92,53,GRAY)
            digits=f'{i:03b}'
            for j,t in enumerate(digits):
                u=x+(j-1)*26
                d.text(u,y-10,'空' if t=='0' else 'd',10.7,INK,'Head')
                d.text(u,y+11,'准' if t=='0' else '禁',10.7,TEAL if t=='0' else OCH)
        return d
    if name=='stair':
        d=Drawing(128,alt='预算从 8 到 27 码，最小记录宽度依次从八降到四、二、一。')
        d.text(8,38,'W',10,INK,'Head')
        d.line(30,11,30,97,DIM);d.arrow(30,97,395,97,DIM,1)
        pts=[(37,14),(107,54),(211,74),(369,84)]
        for j,(x,y) in enumerate(pts):
            d.text(17,y+3,str([8,4,2,1][j]),10,DIM)
            u=pts[j+1][0] if j<3 else 392
            d.line(x,y,u-3,y,TEAL,2.4);d.dot(x,y,3.4,TEAL)
            d.line(x,y+4,x,96,LINE,.9,[3,2])
            d.text(x,111,[8,12,18,27][j],10.4,INK)
        d.text(395,112,'K',10,INK,'Head')
        return d
    if name=='sites':
        d=Drawing(141,alt='甲的卡为早且亮，乙为晚且灭，丙为晚且亮。时间和灯各占一格。')
        for i,a in enumerate('甲乙丙'):
            x=71+134*i;d.rect(x-60,3,120,134,[BLUE,PALE,MILK][i],None,5)
            d.text(x,22,a+'站',11.5,INK,'Head')
            for j,t in enumerate(['时间','灯']):
                u=x-27+54*j;v=['01','10','11'][i][j]
                d.text(u,50,t,10.5,DIM)
                d.lab(u,80,v,45,29,TEAL,WHITE,13)
                d.text(u,114,['早晚','灭亮'][j][int(v)],11.5,INK)
        return d
    if name=='triangle':
        d=Drawing(162,alt='甲、乙、丙位于等边三角形的顶点。圈住甲截到两条线，乙和丙也各截到两条。')
        pts=[(115,24),(47,142),(183,142)]
        for i,p in enumerate(pts):d.line(*p,*pts[(i+1)%3],SKY,2)
        d.rect(60,2,110,72,None,OCH,19,1.5)
        for p,a in zip(pts,'甲乙丙'):d.node(*p,a)
        d.dot(86,74,3.7,OCH);d.dot(144,74,3.7,OCH)
        d.line(171,37,226,37,OCH,1,[3,3]);d.text(234,37,'单看甲与外界的联系',11.7,OCH,'Head','left')
        for i,t in enumerate(['跨出框的线有两条。','圈住乙、丙再各数一次，','每条线都会算到两次。']):
            d.text(234,70+i*24,t,11,INK,'Sans','left')
        return d
    if name=='pairrings':
        d=Drawing(154,alt='左环选五个座位中的一号，右环选四号，合起来是一副座位对。')
        for j,b in enumerate([1,4]):
            x=91+226*j;pts=[(x+59*sin(i*2*pi/5),74-56*cos(i*2*pi/5)) for i in range(5)]
            for i in range(5):d.line(*pts[i],*pts[(i+1)%5],TEAL,1.6)
            for i,p in enumerate(pts):d.node(*p,i+1,TEAL if i+1!=b else OCH,WHITE if i+1!=b else MILK)
            d.text(x,77,['左环','右环'][j],11,INK,'Head')
        d.lab(204,75,'(1, 4)',58,32,OCH,MILK,13)
        return d
    if name=='grid8':
        d=Drawing(202,alt='两只五环的二十五个格子用八种编号覆盖，右侧列出每个编号可以去的两行和两列。')
        pairs=[('13','13'),('13','24'),('24','13'),('24','24'),('35','35'),('35','41'),('41','35'),('52','52')]
        for i in range(5):
            d.text(46+i*33,13,i+1,10,DIM);d.text(13,46+i*33,i+1,10,DIM)
            for j in range(5):
                idx=next(k for k,(a,b) in enumerate(pairs) if str(i+1) in a and str(j+1) in b)
                d.lab(46+33*j,46+33*i,idx+1,31,31,[TEAL,SKY,OCH,INK][idx%4],[PALE,BLUE,MILK,GRAY][idx%4],11)
        d.rect(222,2,184,196,GRAY,None,5)
        for i,t in enumerate(['牌','行','列']):d.text([245,304,371][i],15,t,10.6,INK,'Head')
        for k,(a,b) in enumerate(pairs):
            y=37+k*21
            d.text(245,y,k+1,10.5,TEAL,'Head')
            d.text(304,y,'、'.join(a),10.5,INK)
            d.text(371,y,'、'.join(b),10.5,INK)
        return d
    if name=='rowtickets':
        d=Drawing(106,alt='五行每行至少三次露面，共需十五次。七种牌各出现两次只得十四次。')
        for i,cap in enumerate(['五行至少要','七张至多给']):
            y=27+i*52;d.text(15,y,cap,10.7,INK,'Sans','left')
            for j in range(15-i):
                x=106+j*17
                if j%(3-i)==0:d.rect(x-6,y-12,(3-i)*17-3,24,[PALE,MILK][i],None,3)
                d.dot(x,y,4.2,[TEAL,OCH][i])
            d.text(383,y,str(15-i),12.5,[TEAL,OCH][i],'Head')
        return d
    if name=='contexts':
        d=Drawing(123,alt='左右用相同的独立背景 C，一侧搭配任务 A，另一侧搭配任务 B，比较最低码数。')
        for i in [0,1]:
            x=99+i*212;d.rect(x-91,4,182,114,GRAY,None,5)
            d.lab(x-42,42,'任务 '+'AB'[i],72,40,SKY,BLUE,11.5,SKY)
            d.lab(x+42,42,'背景 C',72,40,TEAL,PALE,11.5,TEAL)
            d.text(x,90,'共用一块牌',11,INK,'Head')
        return d
    if name=='ruler':
        d=Drawing(113,alt='合格谱点的最大读数等于增长率，不超过单份最小码数。')
        d.rect(12,44,386,28,GRAY,None,3)
        d.line(12,72,398,72,INK,1.4)
        for x in range(21,395,14):d.line(x,72,x,64,DIM,1)
        for i,x in enumerate([61,94,157,208,250,279]):d.dot(x,55,4,TEAL)
        d.line(279,24,279,81,OCH,1.7);d.line(381,24,381,81,INK,1.7)
        d.text(279,14,'增长率',11,OCH,'Head');d.text(381,14,'单份',11,INK,'Head')
        d.text(156,95,'一把尺子给出一个读数',10.6,TEAL)
        d.text(301,95,'最右的读数',10.6,OCH)
        return d
    if name=='pairing':
        d=Drawing(177,alt='同向低接低、高接高。反向低接高、高接低。')
        for i,t in enumerate(['同向　0','反向　1']):
            x=102+206*i;d.rect(x-98,3,195,170,[PALE,BLUE][i],None,6)
            d.text(x,23,t,12,INK,'Head')
            for j in (0,1):
                y=68+j*63;u=68+63*(j^i)
                d.line(x-54,y,x+54,u,[TEAL,OCH][j],2.1,[5,4] if j else None)
                d.node(x-54,y,'低高'[j],[TEAL,OCH][j],WHITE,15,11)
                d.node(x+54,u,'低高'[j^i],[TEAL,OCH][j],WHITE,15,11)
        return d
    if name=='parity':
        d=Drawing(138,alt='左表为 01 和 10，右表为 00 和 01。两个表分别有偶数和奇数个 1。')
        for i,rows in enumerate([['01','10'],['00','01']]):
            x=79+i*212
            for j in range(2):
                d.text(x+j*54,16,'R'+str(j+1),10,DIM)
                d.text(x-44,48+j*39,'L'+str(j+1),10,DIM)
                for k,s in enumerate(rows[j]):
                    d.lab(x+k*54,48+j*39,s,50,35,OCH if s=='1' else TEAL,MILK if s=='1' else PALE,13)
            d.text(x+27,125,['两次反向','一次反向'][i],10.5,INK,'Head')
        return d
    if name=='jgrid':
        d=Drawing(179,alt='向右读甲，向下读乙。三行的到达次数分别是 1、1、1 和 1、2、3 和 1、3、6。')
        d.rect(1,1,408,177,GRAY)
        d.text(60,28,'起点',11,DIM,'Head');d.text(349,150,'读完',11,TEAL,'Head')
        for r,row in enumerate([[1,1,1],[1,2,3],[1,3,6]]):
            for j,t in enumerate(row):
                x=112+j*90;y=30+59*r
                if r<2:
                    d.arrow(x,y+17,x,y+40,OCH)
                    if j==0:d.text(x-16,y+29,'乙',10.2,OCH)
                if j<2:
                    d.arrow(x+17,y,x+71,y,SKY)
                    if r==0:d.text(x+45,y-11,'甲',10.2,SKY)
                d.node(x,y,t,TEAL if t>1 else INK,PALE if t>1 else WHITE,14,12.5)
        return d
    if name=='jtri':
        d=Drawing(146,alt='甲不动时乙码有三条分离边，3 连 0，0 连 1，1 连 2，4 孤立。甲做 d 后，5、6、7 两两分离。')
        d.rect(1,1,213,143,GRAY);d.rect(220,1,189,143,PALE)
        d.text(108,19,'甲停在空',11.5,INK,'Head');d.text(315,19,'甲停在 d',11.5,TEAL,'Head')
        d.line(25,66,187,66,SKY,1.8)
        for i,t in enumerate([3,0,1,2]):d.node(25+54*i,66,t,SKY)
        for i,t in enumerate('dcc'):d.text(52+54*i,56,'问 '+t,9.7,SKY)
        d.node(77,111,'4',DIM);d.text(133,111,'没有连线',10.6,DIM)
        pts=[(257,110),(314,49),(371,110)]
        d.chain(pts+[pts[0]],TEAL,1.8,False)
        for i,p in enumerate(pts):d.node(*p,i+5,TEAL)
        for x in (267,361):d.text(x,72,'问 c',10,TEAL)
        d.text(314,123,'问 d',10,TEAL)
        return d
    if name=='jdir':
        d=Drawing(131,alt='若第一行的 0 和 2 相同，执行同一个甲 d 会把它们送到必须分开的 5 和 7，产生矛盾。')
        d.rect(2,1,406,128,GRAY)
        for x,a,b in [(68,0,5),(342,2,7)]:
            d.arrow(x,44,x,87,TEAL)
            d.node(x,28,a,SKY,WHITE,14);d.node(x,103,b,OCH,WHITE,14)
            d.text(x+25 if x<100 else x-25,65,'甲 d',10.5,TEAL,'Head')
        for y,txt,c in [(28,'假设能并在一起',SKY),(103,'问乙的 d，答案相反',OCH)]:
            d.line(90,y,142,y,c,1.3,[3,3] if y==28 else None);d.line(268,y,320,y,c,1.3,[3,3] if y==28 else None)
            d.text(205,y,txt,11,c,'Head')
        d.text(205,65,'同一旧码，同一动作',11,DIM)
        return d
    if name=='jcross':
        d=Drawing(146,alt='从 1750 出发，Y7、Z7 后到 1698，再走 Y3、Z3 后到 1471。Z7、Y7 后到 1697，接相同两个动作后到 979。')
        d.rect(1,1,408,144,GRAY)
        for i,(lhs,a,b,c,bg) in enumerate([('Y7　Z7',1698,1471,TEAL,PALE),('Z7　Y7',1697,979,OCH,MILK)]):
            y=41+74*i
            d.chain([(71,78),(91,78),(107,y),(164,y)],c)
            d.text(137,y-14,lhs,10.6,c,'Head')
            d.arrow(237,y,331,y,c)
            d.text(284,y-14,'Y3　Z3',10.6,DIM,'Head')
            d.lab(201,y,a,58,29,c,WHITE,12,c)
            d.lab(367,y,b,58,29,c,bg,12,c)
        d.lab(40,78,'1750',61,30,INK,WHITE,12,INK)
        d.text(282,78,'后两步完全相同',10,DIM)
        return d
    if name=='jempty':
        d=Drawing(133,alt='第一行能选 49178 和 49180，第二行能选 49180 和 49179，第三行能选 49179 和 75667。没有哪一列三行全有。')
        d.rect(1,1,408,131,GRAY)
        for i,t in enumerate(['49 178','49 180','49 179','75 667']):
            x=119+i*78
            d.text(x,18,t,11.2,INK,'Head')
            for j in range(3):
                y=48+j*32
                if not i:d.text(42,y,['第一行','第二行','第三行'][j],11,DIM,'Head')
                if i in (j,j+1):d.lab(x,y,'可以',58,23,TEAL,PALE,10.5,LINE)
                else:d.line(x-6,y,x+6,y,DIM,1.25)
        return d
    if name=='jmove':
        d=Drawing(149,alt='要从 ABC 排到 ACB 再到 CAB。每一步都把 C 向左移一格。A 和 B 始终按纸带的先后。')
        d.rect(1,1,408,147,GRAY)
        for j,w in enumerate(['ABC','ACB','CAB']):
            y=28+46*j
            d.text(42,y,['原来','挪一次','再挪一次'][j],11,DIM,'Head')
            x=97
            for i,t in enumerate(w):
                d.lab(x+i*56,y,t,43,28,OCH if t=='C' else TEAL,MILK if t=='C' else WHITE,12.5,OCH if t=='C' else TEAL)
            d.text(309,y,['目标是 CAB','跨过 B','跨过 A，排好了'][j],11,INK,'Sans')
            if j:d.arrow(x+(3-j)*56-5,y-30,x+(2-j)*56+6,y-16,OCH,1.65)
        return d
    if name=='jask':
        d=Drawing(147,alt='先问甲和乙。如果甲后入，再比较甲和丙。如果乙后入，再比较乙和丙。第二问中较晚的一个就是答案。')
        d.rect(1,1,408,145,GRAY)
        for y,t,c,fill in [(36,'甲',TEAL,PALE),(111,'乙',OCH,MILK)]:
            d.chain([(102,74),(124,74),(148,y),(193,y)],c)
            d.text(166,y-14,t+'后入',10.6,c,'Head')
            d.lab(246,y,'问'+t+'和丙',91,30,c,fill,11,c)
            d.arrow(297,y,318,y,c);d.text(360,y,'选后入者',11,INK,'Head')
        d.lab(56,74,'问甲和乙',92,31,INK,WHITE,11.5,INK)
        return d
    if name=='width17':
        d=Drawing(133,alt='十七位预算是 131072。宽度三的最低价比预算少 240 码，宽度二的下界比预算多 2984 码。')
        d.text(15,20,'宽度三最低价',10.8,TEAL,'Head','left');d.text(205,20,'预算线',10.8,INK,'Head');d.text(395,20,'宽度二最低价',10.8,OCH,'Head','right')
        for x,t,c in zip([68,205,343],['130 832','131 072','134 056'],[TEAL,INK,OCH]):d.lab(x,54,t,113,32,c,WHITE,12.5,c)
        d.line(68,71,68,88,TEAL);d.line(343,71,343,88,OCH)
        d.arrow(68,88,203,88,TEAL);d.arrow(207,88,343,88,OCH);d.line(205,72,205,104,INK,1.5)
        d.text(129,112,'省下 240',10.6,TEAL);d.text(281,112,'还缺 2 984',10.6,OCH)
        return d
    if name=='courses':
        d=Drawing(129,alt='任选 A、B、C 中的一门或任意两门，三门一起则不允许。')
        for j,title in enumerate(['一门可以','两门也可以','三门超出']):
            x=71+j*134;col=TEAL if j<2 else OCH;bg=PALE if j<2 else MILK
            d.rect(x-61,4,122,121,bg)
            d.text(x,25,title,11.4,col,'Head')
            for i,t in enumerate('ABC'):
                u=x-36+36*i
                d.node(u,61,t,col if i<=j else DIM,WHITE,13,10.8)
                if i<=j:d.dot(u,89,3.6,col)
            d.text(x,107,['例如 A','例如 A、B','A、B、C'][j],9.7,col)
        return d
    if name=='edit':
        d=Drawing(144,alt='先加后撤可直接提交，先撤后加必须补证明 c 才能提交 t。')
        for i,s in enumerate(['ad','da']):
            y=39+i*71
            d.lab(34,y,s,48,37,INK,GRAY,12)
            for j,a in enumerate(s):
                x=109+91*j;d.text(x,y-18,a,11.2,TEAL,'Head')
                d.lab(x,y+6,'加要求' if a=='a' else '撤要求',67,28,TEAL if a=='a' else SKY,PALE if a=='a' else BLUE)
                d.arrow(x+36,y+6,x+53,y+6)
            d.lab(321,y+6,['可直接提交 t','还要等 c'][i],133,36,OCH,MILK,11.3)
        return d
    if name=='splitdesk':
        d=Drawing(151,alt='左册只收 A 后签 C，右册只收 B 后签 C，双方在共同发生 C 处会合。')
        for i,s in enumerate(['A  验券','B  备杯']):
            y=36+i*79;col=[TEAL,SKY][i]
            d.text(35,y,'左右'[i]+'册',11,INK,'Head');d.lab(128,y,s,104,34,col,[PALE,BLUE][i],12)
            d.chain([(181,y),(235,y),(235,75),(275,75)],col,1.6)
        d.lab(334,75,'C  共同发水',114,44,OCH,MILK,12,OCH)
        d.text(334,118,'只做一次',10.6,OCH)
        return d
    if name=='sign':
        d=Drawing(128,alt='A 与左册相连，B 与右册相连，C 同时连到两本册子，共四条参与关系。')
        for i,t in enumerate(['左册','右册']):d.lab(341,33+64*i,t,92,32,INK,GRAY)
        for i,v in enumerate([[0],[1],[0,1]]):
            y=[22,106,64][i];d.lab(61,y,'ABC'[i],71,30,TEAL if i!=2 else OCH,PALE if i!=2 else MILK,12.7)
            for j in v:d.line(98,y,293,33+64*j,TEAL if i!=2 else OCH,1.7)
        return d
    if name=='boxdesk':
        d=Drawing(152,alt='甲手里拿着 52 等待，盒里还保存着 37，乙将从盒里取走 37。')
        d.rect(8,8,114,137,BLUE);d.rect(145,8,120,137,PALE);d.rect(288,8,114,137,MILK)
        for i,t in enumerate(['甲的手里','只能放一张','乙在等什么']):
            x=[65,205,345][i]
            d.text(x,29,t,11.3,INK,'Head')
            col=[SKY,TEAL,OCH][i]
            if i<2:
                d.rect(x-30,54,60,43,WHITE,col,3,1.2);d.text(x,75,['52','37'][i],16,col,'Head')
            else:d.text(x,76,'37',16,col,'Head')
            d.text(x,126,['还得拿稳','旧字在槽中','先取这一张'][i],10,col)
        d.chain([(160,70),(160,104),(250,104),(250,70)],TEAL,2.7,False)
        d.line(97,76,135,76,SKY,1.7,[3,3]);d.line(135,66,135,86,SKY,2.6)
        d.arrow(252,76,314,76,OCH,1.9)
        return d
    if name=='fifo':
        d=Drawing(144,alt='O 经 T 到 D 再经 B 到 W，也能经 B 到 E 再经 T 到 W。W 经 F 重新进入 O。')
        d.diamond((32,72,229,54),['O','D','E','W'],'TBBT',(23,23))
        d.arrow(282,72,348,72,OCH);d.text(314,57,'F',12,OCH,'Head')
        d.lab(374,72,'O',44,28,INK,GRAY,12,LINE)
        return d
    if name=='pinpath':
        d=Drawing(156,alt='一次 F 后，上路 U、下一笔 R、下一笔 T，下路 N、旧笔 V、旧笔 B，两路汇到下一次 F。')
        for i,ls in enumerate([['U','新 R','新 T'],['N','旧 V','旧 B']]):
            col=[TEAL,SKY][i];y=39+i*79
            d.arrow(58,77,92,y,col)
            for j,t in enumerate(ls):
                x=121+j*81
                d.lab(x,y,t,53,28,col,[PALE,BLUE][i],11)
                if j<2:d.arrow(x+27,y,x+52,y,col)
            d.arrow(311,y,346,77,col)
            d.text(202,12+i*132,['释放后，下一笔发来请求','通知后，上一笔送回应答'][i],10.3,col)
        d.lab(31,77,'本次 F',53,29,INK,GRAY)
        d.lab(376,77,'下次 F',57,29,OCH,MILK)
        return d
    if name=='fifo257':
        d=Drawing(138,alt='占用 O 和带下一项的 D 各需 128 个不同位置，八码位已经全满。还需要一个 W。')
        for j in range(2):
            x=10+j*167;col=[TEAL,SKY][j]
            d.text(x+79,15,['O 的 128 个','D 的 128 个'][j],10.8,col,'Head')
            for i in range(128):
                d.rect(x+10*(i%16),32+9*(i//16),7.8,7.1,col,None,1)
        d.text(172,120,'合起来恰好占满 256 个码',10.6,INK)
        d.line(340,24,340,108,OCH,1.3,[3,3]);d.rect(368,59,13,13,OCH,None,2)
        d.text(375,43,'还缺',10.5,OCH);d.text(375,92,'W',12,OCH,'Head')
        return d
    if name=='roles':
        d=Drawing(157,alt='登记 T 独写一位 p，采样 F 写相位 q 和七位数据，归还 B 独写一位 r，分工为一八一。')
        for i,(x,w,t,n,l) in enumerate([(47,88,'Sender','T 登记','1 位'),(205,211,'Relay','F 采样','8 位'),(363,88,'Receiver','B 归还','1 位')]):
            col=[TEAL,SKY,OCH][i];bg=[PALE,BLUE,MILK][i]
            d.rect(x-w/2,5,w,146,bg,None,6)
            d.text(x,27,t,12,col,'Head');d.text(x,53,n,10.8,INK)
            for j,s in enumerate(['p','q1234567','r'][i]):
                d.lab(x+(j-3.5)*24 if i==1 else x,87,s,21,30,col,WHITE,10.5,col)
            d.text(x,126,l if i!=1 else '1 位相位 和 7 位数据',10.6,col,'Head')
        return d
    if name=='waitdata':
        d=Drawing(145,alt='I 带 x 和 J 带 y 的接收同为发布的前提，输出数据只来自 I 的 x。')
        for i,s in enumerate(['I 收 x','J 收 y']):
            y=55+65*i;d.lab(52,y,s,78,35,[TEAL,SKY][i],[PALE,BLUE][i],12)
            d.arrow(92,y,169,85,[TEAL,SKY][i])
        d.lab(214,85,'两路已齐',88,34,INK,GRAY)
        d.arrow(259,85,310,85)
        d.lab(358,85,'O 发 x',86,34,OCH,MILK,12)
        d.chain([(52,36),(52,17),(358,17),(358,65)],OCH,1.55,True,[4,3])
        d.text(207,34,'数据沿虚线来自 I',10.5,OCH)
        return d
    if name=='wm':
        d=Drawing(143,alt='空闲经 I、J 或 J、I 到已齐，再发布 F 到已发，经 B 回到空闲。')
        d.diamond((32,64,195,43),['空闲','收 I','收 J','已齐'],'IJJI',(25,25),sz=10.8)
        d.arrow(248,64,321,64,OCH);d.text(284,50,'F',11,OCH,'Head')
        d.lab(359,64,'已发',71,26,OCH,MILK)
        d.chain([(358,77),(358,131),(32,131),(32,78)],DIM,1.2)
        d.text(260,119,'B  共同归还',10.4,DIM)
        return d
    if name=='marks':
        d=Drawing(160,alt='两枚标志从 00 经 10 或 01 到 11。')
        d.diamond((45,79,320,56),['00','10','01','11'],'IJJI',(23,23),sz=13)
        return d
    if name=='toggles':
        d=Drawing(172,alt='输入左牌先翻 10，再翻到 11。到下一轮右牌先翻，回到 10。')
        for j,t in enumerate(['开始','左先到','右跟上','右先到']):
            x=117+j*82;d.text(x,15,t,10.8,INK,'Head')
            for i,col in enumerate(['0111','0010','0???']):
                v=col[j];y=53+i*46
                if j==0: d.text(12,y,['左牌','右牌','输出牌'][i],10.6,DIM,'Sans','left')
                d.lab(x,y,v,55,32,{'0':TEAL,'1':SKY,'?':OCH}[v],{'0':PALE,'1':BLUE,'?':MILK}[v],13)
        return d
    if name in ('delay6','nooverlap','onepulse','realwave'):
        if name=='delay6':
            start,end,ticks,cut=0,12,[0,2,3,5,6,8,9,11],3
            rows=[('输入 I',[(0,2)]),('输入 J',[(3,5)]),('延迟 I',[(6,8)]),('延迟 J',[(9,11)])]
            alt='两个脉冲从零至二、三至五移动到六至八、九至十一，三时开闸。'
        elif name=='realwave':
            start,end,ticks,cut=-600,1300,[-500,0,244,606,951,1238],0
            rows=[('请求 I',[(-500,-208)]),('请求 J',[(0,292)]),('原件通知',[(244,403),(606,904)]),('共同确认',[(951,1238)])]
            alt='以 J 请求为零点，原件在 244 和 606 皮秒通知，951 皮秒才收到第一次共同确认。'
        else:
            start,end,ticks,cut=0,6,[0,1,2,3,4,5,6],None if name=='nooverlap' else 3.4
            rows=[('输入 I',[(0,2)]),('输入 J',[(3,5)])]
            if name=='nooverlap':
                rows.append(('裸 C 输出',[]))
                alt='不重叠的两段短脉冲直接接入 C 元件，输出始终为零。'
            else:
                rows+=[('均已登记',[(3.4,6)]),('严格式',[(3.4,5)])]
                ticks=[0,2,3.4,5,6];alt='最后的登记在 M 完成，原始输入最迟到 E 结束，只有 M 与 E 之间能通知。'
        h=35*len(rows)+43;d=Drawing(h,alt=alt);X=lambda t:87+(t-start)*301/(end-start)
        for t in ticks:
            x=X(t);oc=t==cut;d.line(x,8,x,h-28,OCH if oc else LINE,1.1 if oc else .7,[3,3])
            tag=str(t).replace('-','−')
            if name=='onepulse' and t in [3.4,5]:tag='M' if t==3.4 else 'E'
            d.text(x,h-13,tag,9.9,OCH if oc else DIM,'Head' if oc else 'Sans')
        for i,(lab,intervals) in enumerate(rows):
            y=31+i*35;c=[TEAL,SKY,OCH,INK][i]
            d.text(7,y-8,lab,10.5,c,'Head','left')
            t=start;pts=[(X(t)-4,y)]
            for a,b in intervals:
                pts.extend([(X(a),y),(X(a),y-17),(X(b),y-17)])
                if b<end:pts.append((X(b),y))
                d.rect(X(a),y-17,X(b)-X(a),17,[PALE,BLUE,MILK,GRAY][i],None,0)
            pts.append((X(end)+5,pts[-1][1]));d.chain(pts,c,1.8,False)
        return d
    if name=='mask':
        d=Drawing(151,alt='q0 与 q1 先做与，d0 与 d1 做或，两边结果再做与，得到通知。')
        for i,(t,x) in enumerate([('q0',0),('q1',0),('d0',1),('d1',1)]):
            y=22+i*36;col=[TEAL,SKY][x];d.lab(31,y,t,44,27,col,[PALE,BLUE][x],12)
            d.arrow(54,y,114,40+72*x,col)
        for i,t in enumerate(['与','或']):
            y=40+i*72;col=[TEAL,SKY][i]
            d.node(134,y,t,col,WHITE,18)
            d.text(196,y-17,['都到了','仍有请求'][i],10.4,col)
            d.chain([(153,y),(227,y),(255,76)],col)
        d.node(275,76,'与',OCH,MILK,18);d.arrow(295,76,338,76,OCH)
        d.text(373,76,'通知',12,OCH,'Head')
        return d
    if name=='pulsewidth':
        d=Drawing(133,alt='原本宽八十皮秒，左边推迟四十八，右边推迟四十六，剩下七十八。')
        for i,(l,r,t) in enumerate([(32,242,'80 ps'),(158,363,'78 ps')]):
            y=15+85*i;d.rect(l,y,r-l,24,[PALE,BLUE][i],[TEAL,SKY][i],2,1.1);d.text((l+r)/2,y+12,t,11,INK,'Head')
        for x,u,t in [(32,158,'+48'),(242,363,'+46')]:
            d.chain([(x,39),(x,68),(u,68),(u,97)],OCH,1.3)
            d.text((x+u)/2,55,t,10.6,OCH,'Head')
        return d
    if name=='twozoom':
        d=Drawing(157,alt='前段取数在 495 皮秒。中间时轴略去。后段末级确认在 61016，第二次取数在 61254 皮秒。')
        for j,t in enumerate(['前段　单位 ps','后段　单位 ps']):
            x=96+218*j;d.rect(x-92,1,184,155,[BLUE,MILK][j])
            d.text(x,21,t,10.4,INK,'Head');d.arrow(x-79,83,x+77,83,INK,1.05)
            for i,(u,a,b) in enumerate([(-52,'0','J 到达'),(13,'495','首取'),(50,'606','再通知')] if not j else [(-45,'61 016','末级确认'),(40,'61 254','再取')]):
                v=x+u;sgn=1 if i%2 else -1
                d.line(v,83,v,83+sgn*16,INK,1)
                d.dot(v,83,3.5,TEAL if not j else OCH)
                d.text(v,83+sgn*26,a,10.3,INK,'Head')
                d.text(v,83+sgn*43,b,9.8,DIM)
        for x in [198,209]:d.line(x-4,93,x+4,73,DIM,1.7)
        return d
    if name=='priorities':
        d=Drawing(113,alt='先后比较一对是否只发一次、用了多少面积、最窄一次高脉冲余多少。')
        for j,(a,b,col,bg) in enumerate([('功能','一对只发一次',TEAL,PALE),('面积','多少平方微米',SKY,BLUE),('脉宽','最少还余多少',OCH,MILK)]):
            x=71+134*j;d.rect(x-60,3,120,106,bg)
            d.text(x,59,a,13,col,'Head');d.text(x,88,b,10.6,INK)
            d.dot(x,25,11,WHITE,col,1)
        return d
    if name=='relation':
        d=Drawing(146,alt='规格已齐对应两个不同的电路状态，内部就绪后再发布。每对都要继续检查。')
        d.text(53,39,'规格',11,INK,'Head');d.text(53,111,'实现',11,INK,'Head')
        d.line(165,40,126,110,TEAL,1.55,[4,3]);d.line(165,40,225,110,TEAL,1.55,[4,3]);d.line(354,40,354,110,TEAL,1.55,[4,3])
        d.lab(165,39,'已齐',79,30);d.lab(354,39,'已发布',79,30)
        d.arrow(207,39,313,39,TEAL);d.text(262,25,'发布',10,TEAL)
        d.lab(122,111,'等内部沿',70,31,SKY,BLUE);d.lab(225,111,'沿已备好',76,31,SKY,BLUE);d.lab(354,111,'送出',77,31,SKY,BLUE)
        d.arrow(158,111,185,111,SKY);d.arrow(265,111,313,111,SKY)
        d.text(171,138,'内部步',9.7,SKY);d.text(289,138,'发布',9.7,SKY)
        return d
    if name=='comparebar':
        d=Drawing(130,alt='最小面积版高脉宽余量十三皮秒，严格式加缓冲为四十四皮秒。')
        for j,(title,z) in enumerate([('最小面积',13),('严格式加缓冲',44)]):
            y=34+51*j;col=[SKY,TEAL][j];d.text(105,y,title,11.3,INK,'Sans','right')
            d.rect(121,y-13,5*z,26,col,None,2)
            d.text(131+5*z,y,f'{z} ps',11.4,col,'Head','left')
        d.text(121,119,'接收高脉宽的最小余量',10.2,DIM,'Sans','left')
        return d
    if name=='board':
        d=Drawing(174,alt='在纸上画一条分界线。B、C 两卡待办，A 已办，从左向右一次只推一张。')
        d.rect(6,6,398,161,PAPER,LINE,8)
        d.line(205,10,205,164,DIM,1.1,[4,5])
        for x,t,c in [(105,'还没办',SKY),(305,'已经办了',TEAL)]:d.text(x,30,t,13,c,'Head')
        for x,t,n,pic,col,bg in [(58,'B','备杯',cup,SKY,BLUE),(149,'C','发水',stamp,SKY,BLUE),(298,'A','验券',ticket,TEAL,PALE)]:
            d.rect(x-36,54,72,93,bg,col,6,1)
            d.text(x,68,t,11,col,'Head');pic(d,x,99,.83,col);d.text(x,132,n,10.6,col)
        d.arrow(193,100,252,100,OCH,2)
        return d
    if name=='triad':
        d=Drawing(139,alt='甲带数据，乙丙也必须登记。三路到齐才发布，统一归还。')
        for i,s in enumerate(['A  甲','B  乙','C  丙']):
            y=23+46*i
            d.lab(52,y,s,82,30,TEAL,PALE,12)
            d.arrow(95,y,173,68,TEAL)
        d.lab(220,68,'三人到齐',91,36,SKY,BLUE,12)
        d.arrow(267,68,308,68,SKY)
        d.lab(357,68,'F  发布',92,36,OCH,MILK,12)
        d.chain([(358,86),(358,124),(170,124)],OCH,1.4)
        d.text(252,111,'R  共同归还',10.4,OCH)
        d.text(284,19,'想一想，数据线该怎么画？',10.4,DIM)
        return d
    if name=='race':
        d=Drawing(125,alt='三个站的最早到达为二、五、四；各再等一单位，经会合、发布、确认、恢复到新一轮。')
        for i,t in enumerate([2,5,4]):
            y=22+i*40
            d.lab(32,y,'ABC'[i]+'  '+str(t),50,26,SKY,BLUE)
            d.arrow(58,y,119,62)
            d.text(80,y-8,'+1',9.8,TEAL)
        for j,(n,tag) in enumerate([('到齐','+2'),('发布','+3'),('确认','+1'),('再开','')]):
            x=146+78*j;d.lab(x,62,n,49,27,TEAL,PALE,10.8)
            if tag:d.arrow(x+25,62,x+53,62);d.text(x+39,49,tag,10,TEAL)
        d.text(278,106,'先取三路中最迟的一个，再往后加。',10.2,DIM)
        return d
    if name=='closing':
        d=Drawing(144,alt='三张空白的事件卡，留给读者写下自己的例子。')
        for i,t in enumerate('ABC'):
            x=69+i*136;col=[TEAL,SKY,OCH][i]
            d.rect(x-58,8,116,126,WHITE,col,7);d.text(x,38,t,19,col,'Head')
            for j in (0,1): d.line(x-39,78+27*j,x+39,78+27*j,LINE,.75)
        return d
    if name=='fromlogs':
        d=Drawing(111,alt='开门 R 分出两路，取量杯 A 和取清水 B 都完成后，才可倒水 C。')
        for x,y,t,c in [(48,55,'R　开门',INK),(203,25,'A　取量杯',SKY),(203,85,'B　取清水',TEAL),(361,55,'C　倒水',OCH)]:
            d.lab(x,y,t,88 if x==203 else 78,30,c,WHITE,11.8,c)
        for y,c in [(25,SKY),(85,TEAL)]:
            d.arrow(88,55,157,y,c);d.arrow(249,y,321,55,c)
        return d
    if name=='twoanswers':
        d=Drawing(126,alt='只给名单，两种可能回答各有一条错例。答 A 时拿 BA，答 B 时拿 AB。')
        d.lab(50,63,'名单 A、B',90,39,SKY,BLUE)
        for i,(q,w) in enumerate([('A','BA'),('B','AB')]):
            y=31+i*64
            d.arrow(97,63,147,y,SKY);d.lab(184,y,'答 '+q,68,32,TEAL,PALE,12)
            d.arrow(221,y,271,y,TEAL)
            d.lab(337,y,'试 '+w+'，答错了',126,34,OCH,MILK,11.8)
        return d
    if name=='twenty':
        d=Drawing(117,alt='每行十个等机会格。AB 一行有八格中奖，BA 一行有两格中奖。')
        for i,(label,c,t) in enumerate([('AB',SKY,8),('BA',TEAL,2)]):
            y=28+42*i
            d.text(24,y,label,12,c,'Head')
            for j in range(10):
                x=68+j*30;d.rect(x-12,y-13,24,26,c if j<t else WHITE, c if j<t else LINE,3,1)
                if j<t:check(d,x,y,.62,WHITE)
            d.text(380,y,str(t)+' 格',11,c,'Head')
        d.text(205,105,'每个勾代表一格中奖的机会。',10.5,DIM)
        return d
    if name=='fillslots':
        d=Drawing(132,alt='五格固定。旧 0 按 a、旧 1 按 c 或 d 的三格用问号留给读者填写。')
        for i,name in enumerate(['a','b','c','d']):d.text(114+82*i,15,name,12,INK,'Head')
        for j,ss in enumerate([['？','1','1','1'],['0','1','？','？']]):
            y=45+35*j;d.text(34,y,'旧 '+str(j),11,INK,'Head')
            for i,t in enumerate(ss):
                q=t=='？'
                d.lab(114+82*i,y,t,72,29,OCH if q else TEAL,MILK if q else PALE,13,OCH if q else None)
        d.text(205,117,'找旧码所在的横行，再找按钮所在的竖列。',10.7,DIM)
        return d
    if name=='paperrows':
        d=Drawing(147,alt='左边两人独立，四格各占四分之一。右边两人总报同一个数，两个对角各占一半。')
        for i,(title,entries,color,bg) in enumerate([('各抛各的',['1/4']*4,SKY,BLUE),('照同一张纸条念',['1/2','0','0','1/2'],TEAL,PALE)]):
            x=9+205*i
            d.rect(x,4,186,137,WHITE,LINE,5,1);d.text(x+93,20,title,11,color,'Head')
            for j in [0,1]:
                d.text(x+80+62*j,45,'乙 '+str(j),10.4,DIM)
                d.text(x+25,75+37*j,'甲 '+str(j),10.4,DIM)
                for k in [0,1]:
                    txt=entries[2*j+k]
                    d.lab(x+80+62*k,75+37*j,txt,56,31,color if txt!='0' else DIM,bg if txt!='0' else GRAY,11.7)
        return d
    if name=='eightbits':
        d=Drawing(118,alt='三个二进制位可以写八张牌，依次写 000、001、010、011、100、101、110、111。')
        for j in range(8):
            x=52+102*(j%4);y=32+54*(j//4)
            d.rect(x-44,y-23,88,46,MILK if j==7 else BLUE,None,6)
            d.text(x,y-9,'第 '+str(j+1)+' 张',10,OCH if j==7 else DIM)
            d.text(x,y+9,format(j,'03b'),14.6,OCH if j==7 else SKY,'Head')
        return d
    if name=='hollow':
        d=Drawing(148,alt='六边形按 L1、R1、L2、R2、L3、R3 成圈，只有 R3 连回 L1 的一条边标 1。')
        coords=[(136,24),(274,24),(346,74),(274,124),(136,124),(64,74)]
        places=[(205,14),(321,37),(321,111),(205,135),(89,111),(89,37)]
        for i,(x,y) in enumerate(coords):
            c=OCH if i==5 else TEAL;u,v=coords[(i+1)%6]
            d.line(x,y,u,v,c,1.7,[4,3] if i==5 else None)
            d.text(*places[i],int(i==5),12,c,'Head')
        for i,((x,y),s) in enumerate(zip(coords,['L1','R1','L2','R2','L3','R3'])):
            d.node(x,y,s,[TEAL,SKY][i%2],WHITE,16,11)
        d.text(205,74,'沿着六条边查一圈',11.7,INK,'Head')
        return d
    if name=='singlewave':
        d=Drawing(151,alt='从 0 到 2 为低电平，2 上升，保持 3 格，5 下降，随后又回到低电平。')
        px=lambda j:65+46*j
        for i in range(8):
            d.line(px(i),40,px(i),120,LINE,.7,[2,3]);d.text(px(i),134,i,10.8,DIM)
        d.text(30,51,'高  1',11,TEAL,'Head');d.text(30,106,'低  0',11,SKY,'Head')
        d.chain([(px(0),106),(px(2),106),(px(2),51),(px(5),51),(px(5),106),(px(7),106)],TEAL,2.4,False)
        d.arrow(px(2)+4,29,px(5)-4,29,OCH,1.1,5)
        d.arrow(px(5)-4,29,px(2)+4,29,OCH,1.1,5)
        d.text((px(2)+px(5))/2,14,'高电平宽 3 格',10.8,OCH,'Head')
        for i,t,sign in [(2,'上升沿',-1),(5,'下降沿',1)]:
            d.dot(px(i),77,3.4,OCH)
            d.text(px(i)+32*sign,76,t,10.6,OCH,'Head')
        return d
    if name in {'gapmeasure','smallcut','hiding','latepair','replaygap','borrow','beforegate','threebands'}:
        from timingart import timed
        return timed(name)
    if name in {'gatecard','threeskews','twoalarms','gateevents','swapcards','firstbit','crossingq','sevenplans','twoledgers','plandrawers','twocores','baregrid'}:
        from cardsart import draw_card
        return draw_card(name)
    if name.startswith('join'):
        from partart import draw
        return draw(name)
    raise KeyError(name)
