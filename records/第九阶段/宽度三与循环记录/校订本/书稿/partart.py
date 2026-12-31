"""从两张票到一整本配置卡。图宽 410 点，字、线和图形可在网页中放大。"""
from art import Drawing, TEAL, SKY, OCH, NAVY, RED, PALE, BLUE, MILK, DIM, LINE, GRAY, WHITE

def draw(name):
    def start(h,s):
        return Drawing(h,alt=s)
    def tag(x,y,t,col=TEAL,bg=PALE,w=72,h=27,fs=12):
        d.lab(x,y,t,w,h,col,bg,fs,col)
    def head(x,y,t,col=NAVY,fs=11.3):
        d.text(x,y,t,fs,col,'Head')
    def arrow(x,u,y,col=TEAL):
        d.arrow(x,y,u,y,col,1.35)
    def note(y,t):
        d.text(205,y,t,10.7,DIM)
    def circle(x,y,t,c=TEAL):
        d.node(x,y,t,c,WHITE,12,11.8)
    if name=='joinDesk':
        d=start(168,'两人各交一张票。门卫只能翻动一张写着 0 或 1 的小纸片，收齐敲一次。')
        for i,t in enumerate('IJ'):
            y=37+65*i;c=(TEAL,SKY)[i]
            d.rect(7,y-21,76,42,(PALE,BLUE)[i],c,5)
            for s in [7,83]:d.dot(s,y,5,WHITE)
            d.line(28,y-18,28,y+18,c,.9,[2,3])
            head(56,y,'票 '+t,c,14)
            d.arrow(94,y,143,56+28*i,c)
        d.rect(151,7,130,124,GRAY,LINE,7)
        head(216,25,'门卫的纸片')
        d.rect(184,42,64,56,WHITE,TEAL,5,1.5)
        head(216,70,'0',TEAL,26)
        head(216,115,'能翻到 1',DIM,10.2)
        arrow(289,328,69,OCH)
        d.dot(365,69,23,MILK,OCH,1.25)
        for j in (-1,0,1):d.line(365+12*j,37+3*abs(j),365+16*j,25+4*abs(j),OCH,1.5)
        head(365,69,'敲',OCH,14);head(365,111,'只敲一下',OCH)
        note(154,'票交过就拿走。规定以外的东西不许留在桌上。')
    elif name=='joinLamp':
        d=start(138,'先看翻面记号，空桌和齐了都读到零。换成三种数，到齐时可以一直读到二。')
        for i,s in enumerate(['空桌','只来 I','全齐']):head(130+i*110,14,s)
        for i,(t,c,b,nums)in enumerate([('翻面',OCH,MILK,'010'),('数人数',TEAL,PALE,'012')]):
            y=49+i*50;head(41,y,t,c)
            for j,x in enumerate([130,240,350]):
                tag(x,y,nums[j],c,b,50,29,14)
                if j<2:
                    arrow(x+30,x+80,y,c)
                    head(x+55,y-10,'IJ'[j],DIM,10.3)
        note(128,'看最左和最右。要是耳朵没有听到，眼睛还能看出来吗？')
    elif name=='joinHands':
        d=start(149,'A 写第一格和第三格。B 写第一和第二格。C 写第二和第三格。')
        for i,t in enumerate(['第一格','第二格','第三格']):head(133+107*i,13,t)
        for i,t in enumerate('ABC'):
            y=41+34*i;circle(32,y,t)
            d.line(49,y,380,y,LINE,.85)
            for j in range(3):
                x=133+107*j
                if not i:d.line(x,25,x,123,LINE,.9)
                if j in ((0,2),(0,1),(1,2))[i]:
                    d.dot(x,y,8,TEAL if not j else SKY,WHITE,1)
                    d.chain([(x-4,y),(x-1,y+3),(x+4,y-3)],WHITE,1.4,False)
                else:d.dot(x,y,4,WHITE,LINE,.9)
        note(137,'打勾的格他可以写。横着数看人，竖着数看格。')
    elif name=='joinTest':
        d=start(140,'一次 I 后再来 I 不该响。一次 J 后再来 I 应该响。共同后续是 I。')
        for i,(a,b,c,clr,fill) in enumerate([('只有 I','仍只有 I','不敲',SKY,BLUE),('只有 J','两人都来','敲一下',TEAL,PALE)]):
            y=32+i*52
            tag(55,y,a,clr,fill,86);arrow(106,185,y,clr)
            d.node(145,y,'I',OCH,MILK,12,11)
            tag(239,y,b,clr,fill,90);arrow(292,324,y,clr);head(364,y,c,clr,12)
        note(125,'中间垫同一张票。两边都许走，回答却必须不同。')
    elif name=='joinTriple':
        d=start(94,'A 与 B，B 与 C 各有一格翻面。三人共同写末格，来过一人即置一。')
        for i,(u,c,b)in enumerate([('A 和 B',TEAL,PALE),('B 和 C',TEAL,PALE),('三人共同',SKY,BLUE)]):
            x=67+138*i;head(x,14,u,c);d.arrow(x,26,x,44,c,1.2,4)
            tag(x,65,('翻面','翻面','置一')[i],c,b,103,30,12)
    elif name=='joinSets':
        d=start(150,'上方两组三人各有五个码，共二十五。下方三组两人各有三个码，共二十七。')
        for i,(width,n,c,b) in enumerate([(132,3,TEAL,PALE),(84,2,SKY,BLUE)]):
            y=34+62*i
            for j in range(6//n):
                x=7+(width+13)*j
                d.rect(x,y-23,width,46,b,c,6)
                for t in range(n):
                    circle(x+(t+.5)*width/n,y,'ABCDEF'[j*n+t],c)
            head(348,y,'5 × 5 ＝ 25' if not i else '3 × 3 × 3 ＝ 27',c,11.8)
        note(138,'同一批票分成两组或三组。每个小框可以单独挑一种状态。')
    elif name=='joinEdges':
        d=start(144,'两组三人各用两条实线连通。组内虚线边可由实线推出。两个方框之间没有边。')
        for j,c in enumerate((TEAL,SKY)):
            a=4+j*211
            d.rect(a,5,190,110,(PALE,BLUE)[j],c,9)
            head(a+95,20,'三人共用一格置一',c,10.5)
            pts=[(a+33,84),(a+95,48),(a+157,84)]
            for k in range(2):d.line(*pts[k],*pts[k+1],c,1.8)
            d.line(*pts[0],*pts[2],OCH,1.35,[5,4])
            for k,(x,y)in enumerate(pts):circle(x,y,'ABCDEF'[3*j+k],c)
        note(133,'每条线是一格两人翻面。虚线那一格可以省。')
    elif name=='joinDrawer':
        d=start(130,'控制码 00 只有零字可配。11 和 01 各能配四个字，共九种。')
        for j,t in enumerate(['两格','零','一','二','三','照片数']):head([42,111,170,229,288,362][j],12,t)
        for i,s in enumerate(['00','11','01']):
            y=39+i*34
            tag(42,y,s,TEAL if i else DIM,PALE if i else GRAY,52,24,11.8)
            for j in range(4):
                x=111+59*j
                if i or j==0:
                    d.dot(x,y,11.5,PALE if not j else BLUE,TEAL if not j else SKY)
                    head(x,y,j,TEAL if not j else SKY,10.5)
                else:d.line(x-5,y,x+5,y,LINE,1.2)
            head(362,y,4 if i else 1,TEAL if i else DIM,12)
    elif name=='joinRange':
        d=start(105,'局部放大到 4096 附近。3855 在左，4617 与 5125 在右。')
        def at(x):return 19+(x-3650)*.225
        d.rect(10,36,at(4096)-10,27,PALE,None,4)
        d.rect(at(4096),36,399-at(4096),27,BLUE,None,4)
        arrow(10,403,50,NAVY)
        for k in (3855,4096,4617,5125):
            x=at(k);c=TEAL if k<4096 else OCH if k==4096 else SKY
            d.line(x,29,x,66,c,1.2);d.dot(x,50,3.7,c);head(x,16,k,c)
        head(53,84,'十二位够',TEAL);head(263,84,'越过 4096，要十三位',SKY)
    elif name=='joinFinish':
        d=start(144,'全齐可以取数。F 取走后标记为一，B 归还后清零。图示取数时清数据的方案。')
        for i,(title,digit,sent,col,bg)in enumerate([('全齐等取',3,0,TEAL,PALE),('已经取走',0,1,OCH,MILK),('下一轮空桌',0,0,SKY,BLUE)]):
            x=53+152*i
            d.rect(x-49,8,98,97,bg,col,6)
            head(x,26,title,col,11.7)
            head(x,55,'数据　'+str(digit),NAVY)
            head(x,83,'已取　'+str(sent),col)
            if i<2:
                arrow(x+53,x+99,60,NAVY);head(x+76,43,'FB'[i],NAVY,12)
        note(129,'图上选的是取走就清数据。即使标志仍齐，也不再许取第二次。')
    elif name=='joinFlow':
        d=start(156,'I 和 J 都是发送的前提，只有 I 写入的 x 送到 O。')
        tag(46,58,'I 收到 x',TEAL,PALE,80)
        tag(46,111,'J 收到 y',SKY,BLUE,80)
        d.arrow(92,58,153,79,NAVY,1.35);d.arrow(92,111,153,91,NAVY,1.35)
        tag(207,85,'允许发送',NAVY,GRAY,96)
        arrow(262,311,85,NAVY);tag(362,85,'O 送出 x',TEAL,PALE,84)
        d.chain([(45,40),(45,18),(362,18),(362,67)],TEAL,1.5,True,[5,3])
        d.rect(132,5,145,27,WHITE,None,3);head(205,18,'沿虚线找数据来源',TEAL)
        note(144,'实线读先后条件，虚线读送走的是哪一份。')
    elif name=='joinLift':
        d=start(139,'末两路圈 03 和 13。四对中的 01、33 可用，来自原末字 1、3。')
        for j,t in enumerate(('末两路','列出组合','查到的行','四路的末项')):head((48,154,266,366)[j],12,t)
        for j,t in enumerate(['03','13']):tag(48,46+56*j,t,SKY,BLUE,66)
        arrow(89,109,74,SKY)
        for j,t in enumerate(['01','03','31','33']):
            y=34+j*27
            if j in (0,3):
                tag(154,y,t,TEAL,PALE,68,22,11);arrow(196,233,y)
                head(266,y,str(1 if not j else 3),TEAL,12)
                d.arrow(286,y,332,66+14*(j>0),TEAL,1.25)
            else:head(154,y,t,DIM);d.line(135,y,173,y,OCH,1.2)
        tag(368,74,'13',TEAL,PALE,56,32,13)
    elif name=='joinCut':
        d=start(145,'红行左格甲乙，右格丙。蓝行左格丙，右格丁。丙在两处出现。')
        for i,x in enumerate([134,246]):head(x,13,['左列','右列'][i])
        for j,(title,col,bg)in enumerate([('红行',RED,MILK),('蓝行',SKY,BLUE)]):
            y=48+j*47;head(38,y,title,col)
            for i in range(2):
                x=134+112*i
                tag(x,y,['甲、乙','丙','丙','丁'][2*j+i],col,bg,105,40,12)
            head(358,y,['甲乙丙','丙丁'][j],col,11.6)
        head(134,132,'甲乙丙',TEAL);head(246,132,'丙丁',TEAL)
    elif name=='joinGrid':
        d=start(161,'四行分别有 25、25、24、11 张。占十二格，共 85 张。')
        for i in range(4):head(92+58*i,11,i,SKY)
        head(349,11,'行内合计')
        for i,row in enumerate([[9,6,9,1],[6,10,9,0],[9,9,6,0],[1,0,0,10]]):
            y=37+i*32;head(36,y,i,TEAL)
            for j,n in enumerate(row):
                x=92+58*j
                d.rect(x-27,y-14,54,28,PALE if n else GRAY,LINE,2,.65)
                if n:head(x,y,n,TEAL,11.6)
                else:d.dot(x,y,1.7,DIM)
            head(349,y,sum(row),NAVY,12)
    elif name=='joinSwap':
        d=start(141,'交换两份相同的 01 名单，订单没变。卡 012 换成了 102。')
        for j,(title,headings)in enumerate([('原来',['0','1','2']),('交换后',['1','0','2'])]):
            a=5+j*230;head(a+85,13,title)
            for k,t in enumerate(['01','01','23']):
                x=a+32+53*k
                tag(x,44,t,SKY,BLUE,44,25,11.7)
                tag(x,90,headings[k],TEAL,PALE,44,26,12)
        arrow(184,226,44,DIM);arrow(184,226,90,OCH)
        note(128,'上面一排照旧，下面一排要变。选卡的人看得出吗？')
    elif name=='joinScale':
        d=start(119,'四处各半克。圈 01 至少一克，圈 23 也至少一克。')
        for j in range(2):
            x=6+205*j;c,bg=(TEAL,PALE) if not j else (SKY,BLUE)
            d.rect(x,7,192,74,bg,c,7)
            for a in range(2):
                u=x+49+a*94;circle(u,29,2*j+a,c);head(u,60,'半克',c,11.2)
            head(x+96,100,'这两处合起来一克',c,10.9)
    else:raise KeyError(name)
    return d
