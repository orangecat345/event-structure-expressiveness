"""A4 随书练习纸。按课分发，含可剪卡、空白记录表和结业挑战。"""
from typeset import *
from reportlab.lib.pagesizes import A4
PW,PH=A4
X=45;Y=PH-54;MW=PW-2*X
GUIDE=[
('先把卡摆好','把错在第一步的记录和走到中途才错的记录分开。'),
('补齐没画的关系','画完箭头，再看看有哪些冲突会传给后面的事件。'),
('把同一段后续接两次','“可以接下一步”和“可以把同一条路接到底”要分别检查。'),
('分开数路和数照片','先写清你数的是什么，再写为什么没有遗漏。'),
('把灯画在桌角','同一个按钮按完即使用过，灯没有变化也要记一次动作。'),
('先给窗口画帘子','两次提问，哪些东西看得见，哪些已被挡住？'),
('先把表头排成对','从目标时间减去第一段用时。由此找出最能区分各行的列。'),
('画十张入场券','用圈表示上午、下午两组。条件变了，统计范围也要重画。'),
('找出合并会错的两行','每次把两行放到同一位换牌人面前。他手里的资料完全一样吗？'),
('画边，再涂色','线代表不能同码。找到一套着色后，别忘了排除更省的做法。'),
('先写出 c 和 d 能看什么','完整走法只允许 b、dac、cab、cba 及其前缀。'),
('把码、位和宽度分栏','W 数同一类里的最多码数。预算算整张机器的码。'),
('把每张登记卡变成一位','本站两栏相同写 0，不同写 1。广播的值每轮固定。'),
('给每张票圈定一组座位','同一种票发到的座位不能相邻。检查首尾也相邻。'),
('找出旧码列和动作行','五码表见课本。多起点指同一张表可从不同初码开始。'),
('圈住四个角','把自己翻过的行、列各记一次，方便别人照你的办法复核。'),
('只改变一项能力','反例要保留同一批名字。任意两门可选并不保证三门也可选。'),
('让一件事只发生一次','纸上可以有多个 C，签字人共同完成的动作只有一个。'),
('拿两张便条演示','T 登记，F 采样，B 归还。把盒里旧字和手中下一字分别圈住。'),
('先给 p、q、r 写列名','T、F、B 分别只翻 p、q、r。w 看 p 与 q，o 看 q 与 r。'),
('分别画控制路径和数据路径','I、J 并收，到齐发布 F，送出 I 的数据，B 共同归还。'),
('做完一步就写一次旧输出','两路相同取共同值，不同保持。严格式为两个标志都高且仍有请求。'),
('先平移，再遮掉没到齐的部分','区间 [a,b) 包括 a，不包括 b。把时间单位写在轴的右端。'),
('逐行划去不合格的方案','课本实测表是这道题的已知条件。注意面积口径与时间单位。')]
def header_sheet(c,title,cap,n=None):
    no=c.getPageNumber()
    printtext(c,X,32,BOOK+'    /    随书练习纸',11,TEAL,'Head')
    printtext(c,PW-X,32,'姓名                                日期                         ',10.6,DIM,'Sans','right')
    line(c,X,47,PW-X,47,TEAL,1)
    wid=badge(c,X,77,cap,WHITE,TEAL,11.5,0,24)
    printtext(c,X+wid+12,77,title,19.5,INK,'Head')
    line(c,X,PH-48,PW-X,PH-48,DIM,.7)
    if n:
        footer=f'课本第 {serial(lref(n))} 页开课    /    原题第 {serial(xref(n))} 页    /    解答第 {serial(aref(n))} 页'
    else:
        footer='配套学习用纸     ·     Y.jinyu    LZU Async lab     ·     MITNC-1.0 许可见附件'
    printtext(c,X,PH-29,footer,9.7,DIM)
    printtext(c,PW-X,PH-29,f'{no:02d}',12,TEAL,'Head','right')
def cardpage(c):
    header_sheet(c,'剪开就能用的事件卡','工具 1')
    para(c,X,107,'这一张请单面打印。沿方框外沿剪开。需要自己命名时，在背面写字。最下面三条沿中间虚线对折，每条就有一面 0、一面 1。没法打印也可以照着抄。',MW,12.5,21)
    tags=[('A','验券'),('B','备杯'),('C','发水'),('D','盖章'),('a','按钮'),('b','按钮'),('c','按钮'),('d','按钮'),('T','登记'),('F','采样或发布'),('B','归还'),('R','回执'),('I','输入一路'),('J','输入另一路'),('37','第一张便条'),('52','第二张便条')]
    for i,(k,t) in enumerate(tags):
        x=X+i%4*(MW+10)/4;y=173+(i//4)*104;w=(MW+10)/4-10
        rect(c,x,y,w,94,WHITE,DIM,3,.86)
        printtext(c,x+w/2,y+34,k,24,INK,'Head','center')
        line(c,x+11,y+57,x+w-11,y+57,LINE,.7,[2,3])
        printtext(c,x+w/2,y+75,t,11,TEAL,'Sans','center')
    printtext(c,X,610,'三枚相位牌',13.7,TEAL,'Head')
    for i,k in enumerate('pqr'):
        x=X+i*(MW+12)/3;y=632;w=(MW+12)/3-12
        rect(c,x,y,w,102,WHITE,DIM,2,.9)
        line(c,x+w/2,y+1,x+w/2,y+101,DIM,.75,[4,3])
        for j in (0,1):
            u=x+(j+.5)*w/2
            printtext(c,u,y+27,k,14,DIM,'Head','center')
            printtext(c,u,y+65,j,25,TEAL if j==0 else INK,'Head','center')
    printtext(c,X,761,'也可用三枚不同大小的硬币，分别代替 p、q、r。',10.6,DIM)
    c.showPage()
def template(c,x,y,w,labels,ratios,n,h):
    z=x
    rect(c,x,y,w,28,GRAY,None,1)
    for j,(t,r) in enumerate(zip(labels,ratios)):
        a=r*w/sum(ratios)
        printtext(c,z+a/2,y+14,t,10.5,INK,'Head','center')
        line(c,z,y,z,y+28+n*h,DIM,.54);z+=a
    line(c,z,y,z,y+28+n*h,DIM,.54)
    for i in range(n+1):
        line(c,x,y+28+i*h,x+w,y+28+i*h,DIM,.54)
    line(c,x,y,x+w,y,DIM,.54)
def logpage(c):
    header_sheet(c,'今天这条路是怎么走的','工具 2')
    para(c,X,106,'先把卡摆在左边。右边给每张卡留一个固定位置。每推一张，填一行。若不能推，写下缺什么，桌面和记号保持原样。',MW,12.4,20.5)
    for i,t in enumerate(['待办区','已办区']):
        x=X+i*(MW/2+5)
        rect(c,x,164,MW/2-5,158,WHITE,DIM,5,.72)
        printtext(c,x+14,184,t,11.5,TEAL,'Head')
    printtext(c,X,349,'一次只动一张',13.4,TEAL,'Head')
    template(c,X,368,MW,['第几步','想推的卡','许不许，为什么','已办区的卡','留下的记号'],[1,1.4,2.7,2,1.9],7,34)
    for i,t in enumerate(['另一条同样到达这里的路','若要分开这两条路，我还想问']):
        y=678+i*65
        printtext(c,X,y,t,11.8,INK,'Head')
        line(c,X,y+32,PW-X,y+32,DIM,.6)
    c.showPage()
def one(c,n):
    p=KEYS[xref(n)];bs=p.blocks;ac=TEAL
    header_sheet(c,p.title,'练习 '+str(n),n=n)
    intro,help=GUIDE[n-1]
    y=107
    printtext(c,X,y+7,short(n)+'  /  '+CHAPTERS[n][0].title,10.8,DIM,'Head')
    y+=27
    main=[b for b in bs if b[0] not in ('box','hint')]
    him=[block(None,b,X,y,MW,12.8,1,ac,PALE) for b in main]
    tail=block(None,('box','动笔前',help),X,0,MW,11.6,1,ac,PALE)+52
    room=(Y-y-tail-sum(him)-len(main)*10)
    # 留给每题的空间以整行分配，最后一题通常需要更多解释。
    num=int(room//26)
    if num<6:ISSUES.append(('paper',n,num))
    lines=[num//3,(num+1)//3,(num+2)//3];j=0
    for b in main:
        y+=block(c,b,X,y,MW,12.8,1,ac,PALE)+10
        if b[0]=='q':
            for i in range(lines[j]):line(c,X+25,y+i*26+14,PW-X,y+i*26+14,'#B0C0C3',.6)
            y+=lines[j]*26;j+=1
    if y>Y-tail+1:ISSUES.append(('workbook fullness',n,y,Y-tail))
    block(c,('box','动笔前',help),X,Y-tail+3,MW,11.6,1,ac,PALE)
    printtext(c,X,Y-20,'做完再问自己',10.5,INK,'Head')
    for i,t in enumerate(['我试过两种走法','我能解释理由','我找到了错例或边界']):
        xx=X+96+i*131
        rect(c,xx,Y-24,9,9,None,DIM,1,.7);printtext(c,xx+15,Y-20,t,10,DIM)
    c.showPage()
def grad(c):
    header_sheet(c,'三人接力站的行为和结构','结业 1')
    y=108
    for b in KEYS['exam'].blocks[:2]:y+=block(c,b,X,y,MW,12.7,.85,TEAL,PALE)+8
    y+=10
    printtext(c,X,y,'一　从空桌起画图，写出每层的许可',13,TEAL,'Head')
    rect(c,X,y+21,MW,180,None,LINE,3)
    y+=226
    printtext(c,X,y,'二　按两种不同的观察要求分别给出位数。说明为什么不能更少。',12.3,TEAL,'Head')
    for i in range(4):line(c,X,y+36+i*32,PW-X,y+36+i*32,LINE,.7)
    printtext(c,X,766,'把甲的数据线单独描粗。回到课本第 '+str(serial('examkey'))+' 页核对。',10.7,DIM)
    c.showPage()
    header_sheet(c,'给通信和速度各画一条下界','结业 2')
    y=106
    for b in KEYS['exam2'].blocks:
        if b[0]=='fig':continue
        y+=block(c,b,X,y,MW,12.3,.91,TEAL,PALE)+9
    printtext(c,X,y+18,'三　一次固定长度消息',12.5,TEAL,'Head')
    template(c,X,y+38,MW,['问题','要区分几种情况','传几位','怎样传'],[2,3,1.5,3],2,34)
    y+=168
    printtext(c,X,y,'四　在时间轴上标出各处最早时刻，再写出不能保证的那一项。',12.4,TEAL,'Head')
    rect(c,X,y+16,MW,742-y-16,None,LINE,3)
    printtext(c,X,767,'回到课本第 '+str(serial('examtime'))+' 页核对。第一次做错的地方最值得留下来。',10.7,DIM)
    c.showPage()
def practice(c):
    header_sheet(c,'两根手指查一次表','研究 1')
    para(c,X,106,'先把手指放在“空、空”。甲只管行，乙只管列。F 代表 cab 或 cba。走完第一条路，手指回到起点再走第二条。',MW,12.5,20)
    grid=next(b for b in KEYS['jtable'].blocks if b[0]=='tab')
    h=block(c,grid,X,163,MW,12.5,1,TEAL,PALE)
    y=163+h+25
    printtext(c,X,y,'一　每走一步，写下读到的码。',12.7,TEAL,'Head')
    y+=16
    template(c,X,y,MW,['按什么顺序走','起点','第一步','第二步','第三步','读完的码'],[2.6,1,1,1,1,1.1],2,36)
    for j,t in enumerate(['乙 c、甲 c、甲 b、乙 a','乙 c、乙 a、甲 c、甲 b']):
        printtext(c,X+8,y+46+j*36,t,10.8,INK)
    y+=127
    printtext(c,X,y,'二　17 位保留 241 个位置，还能装下几码？查课本第 205 页。',12.5,TEAL,'Head')
    template(c,X,y+16,MW,['要求','三宽最低价','四宽最低价','选哪档','还剩几码'],[2,1.7,1.7,1.35,1.45],2,35)
    for j,t in enumerate(['只比码数','跨台可以换序']):
        printtext(c,X+9,y+62+j*35,t,11,INK)
    printtext(c,X,765,'把保留数换成 240 再试一遍。把选择发生变化的那一行圈出来。',11,DIM)
    c.showPage()
    header_sheet(c,'用夹子走完两轮','研究 2')
    para(c,X,107,'三　把课本第 208 页的末码按“是不是 53 695”分堆。把五个数字填在两格内。这样做能让原来不用问的比较突然变得必需吗？',MW,12.3,20)
    template(c,X,161,MW,['是','否'],[1,2.2],1,41)
    line(c,X,261,PW-X,261,DIM,.6)
    printtext(c,X,295,'四　先做一次接力，夹子放在哪里？',13,TEAL,'Head')
    para(c,X,314,'准备两张卡和一枚夹子。甲先入场并翻面，乙再入场。把下面两行分别走一次。记录“没夹”“甲暂夹”“乙暂夹”“甲夹牢”或“乙夹牢”。',MW,12.2,20)
    template(c,X,370,MW,['接下来两步','起先','第一步后','第二步后','甲再入并翻面后'],[1.95,1.05,1.25,1.35,1.8],2,35)
    for j,t in enumerate(['乙翻面、甲退出','甲退出、乙翻面']):
        printtext(c,X+8,415+j*35,t,10.9,INK)
    printtext(c,X,508,'五　甲两轮、乙四轮，最后一轮都不退出。一共必须列几对？',12.8,TEAL,'Head')
    template(c,X,529,MW,['比较的动作','甲有几次','乙有几次','这一类查几对'],[2,1.4,1.4,1.8],3,34)
    for j,t in enumerate(['甲入与乙入','甲翻与乙退','甲退与乙翻']):
        printtext(c,X+8,574+j*34,t,11,INK)
    printtext(c,X,696,'总数和我的理由',11.6,INK,'Head')
    line(c,X,733,PW-X,733,DIM,.6)
    printtext(c,X,765,'夹子游戏的两条路见课本第 213 页，其余题目回到第 219 页核对。',10.9,DIM)
    c.showPage()


def time_sheets(c):
    def head(number,title):
        k='time'+str(number)
        c.bookmarkPage(k);c.addOutlineEntry(title,k,0)
        header_sheet(c,title,'时差 '+str(number))
    def cap(y,t):printtext(c,X,y,t,12.7,TEAL,'Head')
    def intro(y,t):para(c,X,y,t,MW,12.2,20.2)
    def rule(y,n=1):
        for i in range(n):line(c,X,y+36*i,PW-X,y+36*i,DIM,.56)
    def finish(source):
        printtext(c,X,764,'课本第 '+source+' 页    /    核对题解请翻第 244 页。标出你自己改正的一步。',10.6,DIM)
        c.showPage()
    head(1,'两段颜色之间')
    intro(108,'第一题。把 I 亮起的时刻写成 0。J 比它早 310，I 宽 180。横线上的小格各是 10 ps。先在两张图上画 I，再换一支笔画 J。')
    for j,w in enumerate([250,320]):
        y=166+175*j
        cap(y,'第 '+str(j+1)+' 次     J 宽 '+str(w))
        for i,t in enumerate(['J','I']):
            v=y+42+i*40
            printtext(c,X+4,v,t,12.5,TEAL if i==0 else SKY,'Head')
            pos=lambda n:X+31+(MW-46)*(n+310)/490
            for k in range(-310,181,10):
                x=pos(k)
                big=k in (-310,-250,-200,-150,-100,-50,0,50,100,150,180)
                h=7 if big else 3
                line(c,x,v-h,x,v+h,INK if big else DIM,.74 if big else .42)
                if big and i==1:
                    printtext(c,x,v+20,str(k).replace('-','−'),9.6,DIM,'Sans','center')
            line(c,pos(-310),v,pos(180),v,INK,.7)
        printtext(c,X,y+136,'空白共                       ps，重叠共                       ps。我减去的是先到那路的宽。',11.5,INK)
    cap(515,'若只能再量一件事，想量什么？')
    rule(555,2)
    cap(635,'能否只看两次亮起就确定通知几次？写一个理由。')
    rule(680,2)
    finish('220、243')
    head(2,'关灯要等多久')
    intro(108,'第二题。快冷闭环，I 先、J 后，数据稳定。等 32 才灭，等 43 才亮。第二路在 215 送到门前。请用自己算出的数，判断来不来得及。')
    cap(164,'先把第 235 页的两行补好，再把 I 的提前量往回挪 1。')
    template(c,X,185,MW,['哪一行','开始等','等多久','本来何时灭','215 时灭了吗','低电平多长'],[1.45,1.15,1.1,1.45,1.65,1.45],3,37)
    for i,words in enumerate([['引脚','189','33'],['闭环','182','32'],['闭环少早 1','183','32']]):
        for left,s in zip([7,96,164],words):printtext(c,X+left,232+37*i,s,10.7,INK)
    cap(366,'再回到闭环，给先到的那一路加宽 10。')
    intro(388,'I 不提前时，第一支路原来在 339 熄。现在何时熄？高电平至少 62，低电平至少 44。写下四个端点。')
    template(c,X,434,MW,['提前多少','出现两段的起点','内圈起点','内圈终点','出现两段的终点'],[1.4,1.8,1.4,1.4,1.8],2,42)
    printtext(c,X+9,483,'加宽前',11,INK)
    printtext(c,X+9,525,'加宽后',11,INK)
    cap(594,'加宽后提前 166，能否满足低脉宽要求？演算一遍。')
    rule(637,3)
    finish('235、236')
    head(3,'消息与借章')
    intro(108,'第三题。把 A、B 和 C 分别看作引 0、引 1200 和环。请先给相邻的硬币涂不同颜色。再按题意添一条线，在右边画出新方案。D 暂时和谁都没连线。')
    for j,t in enumerate(['第一次','加线以后']):
        a=X+j*(MW+16)/2
        rect(c,a,169,(MW-16)/2,162,WHITE,LINE,4)
        printtext(c,a+12,188,t,11.6,TEAL,'Head')
        points=[(52,251),(122,217),(122,290),(193,251)]
        for i in (1,2):line(c,a+52,251,a+points[i][0],points[i][1],INK,1.4)
        for i,(x,y)in enumerate(points):
            dot(c,a+x,y,18,WHITE,DIM,.9)
            printtext(c,a+x,y,'ABCD'[i],11.5,INK,'Head','center')
    cap(358,'C 能借谁的颜色？送信人还要知道什么？')
    rule(394)
    cap(432,'第四题。只有一路时，先回一句话值不值？')
    template(c,X,456,MW,['要答哪种','先回几位','可选正向消息数','正向用几位','共几位'],[1.55,1.4,2,1.6,1.4],6,32)
    for i in range(6):
        printtext(c,X+11,500+i*32,'五类' if i<3 else '过没过',10.8,INK)
        printtext(c,X+139,500+i*32,i%3,11,INK,'Head')
    printtext(c,X,708,'把这张表与三路那张表放在一起。圈出回话省位的情形。',11.5,DIM)
    finish('230、232、233')
    head(4,'给一列写评语')
    intro(108,'第五题。请在同一张输入表上做选择。最小脉宽 181，允许数据最晚到 72。填写所查的范围，再把结论补齐。')
    cap(165,'一　哪些题要做？请写出个数。')
    template(c,X,185,MW,['脉宽档','迟到档','时差档','数据','工艺角','每列一共几题'],[1,1,1,1,1,1.8],1,40)
    cap(286,'二　再加一项回放要求，原来的推荐还成立吗？')
    template(c,X,309,MW,['资格','有几列可选','推荐者或无解','按什么代价选','依据在哪一页'],[1.7,1.4,1.75,1.75,1.55],2,44)
    for i,t in enumerate(['原题','另查回放']):printtext(c,X+9,359+44*i,t,11,INK)
    cap(462,'三　用一句话给出有边界的建议。')
    rule(501,2)
    cap(582,'四　读懂 49 152 道新题。下面两个“对”各有多少次？')
    template(c,X,604,MW,['什么对了','几次','举一笔预测对了、电路却没过的例子'],[2.1,1.4,4.6],2,42)
    for i,t in enumerate(['预测与仿真相合','电路符合要求']):printtext(c,X+9,653+42*i,t,10.8,INK)
    finish('239、240、242')

def workbook():
    file=OUT/'pdf'/'随书练习纸.pdf'
    c=canvas.Canvas(str(file),pagesize=A4,pageCompression=1,invariant=1,lang='zh-CN')
    c.loose=True;c.setTitle('分析事件结构 · 随书练习纸');c.setAuthor(AUTHOR+' · '+LAB)
    for j,(title,fun) in enumerate([('剪卡',cardpage),('记录表',logpage)]):
        k='sheet'+str(j);c.bookmarkPage(k);c.addOutlineEntry(title,k,0);fun(c)
    for n in CHAPTERS:
        k=xref(n);c.bookmarkPage(k);c.addOutlineEntry(short(n)+' '+CHAPTERS[n][0].title,k,0);one(c,n)
    c.bookmarkPage('capstone');c.addOutlineEntry('结业挑战','capstone',0)
    grad(c)
    c.bookmarkPage('supplement');c.addOutlineEntry('研究补课','supplement',0)
    practice(c);time_sheets(c)
    from exchange_sheets import exchange
    from part_sheets import part
    exchange(c);part(c);save(c,file)
    print('Workbook',len(CHAPTERS)+18,'pages',ISSUES,'missing',sorted(MISSING))
if __name__=='__main__':workbook()
