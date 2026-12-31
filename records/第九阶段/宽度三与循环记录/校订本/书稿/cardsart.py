"""图中暗示的数字与文字各有独立核验。版心宽 410 点。"""
from art import Drawing,TEAL,SKY,NAVY,INK,OCH,RED,PALE,BLUE,LINE,GRAY,MILK,WHITE,DIM

def draw_card(name):
    if name=='gatecard':
        d=Drawing(142,alt='上下两行的 J 都已夹住。I 持续 46 皮秒没夹住，47 皮秒夹住。两个圆标示两个夹子。')
        for k,caption in enumerate(['请看按钮','I 的记号','J 的记号','接收结果']):
            d.text([53,160,257,355][k],13,caption,10.7,DIM,'Head')
        for i in range(2):
            y=49+56*i
            d.rect(2,y-22,406,47,GRAY if not i else PALE,r=6)
            d.text(53,y,'I 宽 '+str(46+i),13,NAVY,'Head')
            for j,x in enumerate([160,257]):
                ok=bool(i or j)
                d.dot(x-15,y,10,TEAL if ok else WHITE,TEAL if ok else OCH)
                if ok:d.chain([(x-20,y),(x-16,y+4),(x-10,y-4)],WHITE,1.8,False)
                d.text(x+16,y,'有'if ok else'空',12,TEAL if ok else OCH,'Head')
            d.arrow(294,y,310,y,DIM,1.15)
            d.text(355,y,'收到一次'if i else'漏发',12,TEAL if i else RED,'Head')
        return d
    if name=='threeskews':
        d=Drawing(155,alt='I 提前 0、1、2 时，通知起止分别为 601 到 740、601 到 739、600 到 740。小图只放大两个端点，省略中段。')
        for x,t in [(38,'I 提前'),(134,'起点'),(275,'终点'),(367,'高了多久')]:d.text(x,11,t,11,DIM,'Head')
        for i,(a,b)in enumerate([(601,740),(601,739),(600,740)]):
            left=113+20*(a-600);right=278-20*(740-b);y=43+36*i
            c=TEAL if i!=1 else OCH
            d.text(38,y,i,12,c,'Head')
            d.chain([(82,y+8),(left,y+8),(left,y-8),(189,y-8)],c,1.8,False)
            d.chain([(207,y-8),(right,y-8),(right,y+8),(306,y+8)],c,1.8,False)
            for x in (194,200):d.line(x-2,y-2,x+2,y-14,DIM,1.2)
            d.text(left+18,y+3,a,10.7,INK,'Sans')
            d.text(right-17,y+3,b,10.7,INK,'Sans')
            d.lab(367,y,b-a,56,24,c,PALE if i!=1 else MILK,12,c)
        d.text(205,145,'只放大两端，中间省略。所有数都用皮秒。',10.1,DIM)
        return d
    if name=='twoalarms':
        d=Drawing(130,alt='左钟计算 239 减 98 等于 141。右钟计算 240 减 85 等于 155。141 先响。')
        for i,(x,c,col,left,cut) in enumerate([(100,TEAL,PALE,239,98),(310,SKY,BLUE,240,85)]):
            d.rect(x-97,2,194,95,col,r=7)
            d.text(x,18,'I 先到'if i==0 else'J 先到',11,c,'Head')
            d.text(x,41,f'{left}  −  {cut}',15,INK,'Head')
            d.lab(x,74,f'{left-cut}  ps',107,29,WHITE,c,14)
        d.text(205,115,'先响的是左钟。数据最晚在 141 赶到。',11.4,INK,'Head')
        return d
    if name=='gateevents':
        d=Drawing(149,alt='请求 I、J 各走两个分支。写入的两个标志都要有。延迟到达的一段脉冲只要至少一条路提供。再看门何时导通。')
        for i,y in enumerate((33,111)):
            c=TEAL if not i else SKY;z=PALE if not i else BLUE
            d.node(23,y,'IJ'[i],c,WHITE,14)
            d.line(37,y,48,y,c)
            for j in [0,1]:
                v=y+(-16 if j==0 else 16)
                d.chain([(48,y),(48,v),(65,v)],c,1.2)
                d.lab(108,v,('写标志'if j==0 else'延迟链')+' '+'IJ'[i],83,25,c,z,11)
            d.chain([(150,y-16),(166,y-16),(166,31),(211,31)],TEAL,1.2)
            d.chain([(150,y+16),(186,y+16),(186,113),(211,113)],SKY,1.2)
        for y,t,col,c in [(31,'两个都要有',PALE,TEAL),(113,'至少来一段',BLUE,SKY)]:
            d.lab(257,y,t,88,32,c,col,12,c)
            d.chain([(302,y),(319,y),(319,72),(339,72)],DIM,1.2)
        d.dot(319,72,2.5,DIM)
        d.lab(374,72,'通知门',65,35,INK,MILK,11.5,OCH)
        return d
    if name=='swapcards':
        d=Drawing(152,alt='左右两幅表里右侧最低宽度都没有动。左侧的 65 和 132 换位，第三行变为 65 配 52。')
        for k,x in enumerate([94,316]):
            d.text(x,10,['换位以前','换位以后'][k],11.5,INK,'Head')
            for i,y in enumerate([36,65,94,123]):
                a=([65,131,132,132],[132,131,65,132])[k][i]
                b=[131,131,52,52][i];bad=a==65 and b==52
                d.text(x-78,y,'一二三四'[i],10.8,DIM,'Sans')
                d.lab(x-38,y,a,52,22,TEAL,PALE,11.5,OCH if i in(0,2)else None)
                d.text(x+1,y,'配',10,DIM)
                d.lab(x+40,y,b,52,22,SKY,BLUE,11.5)
                d.text(x+79,y,'停'if bad else'可',11.4,RED if bad else TEAL,'Head')
        d.arrow(193,66,217,66,OCH)
        return d
    if name=='firstbit':
        d=Drawing(143,alt='先问 U 是否大于 98。回答否时回信 927 种，回答是时 932 种。两种信都装得下 10 位。')
        d.lab(62,70,'U 大于 98 吗',118,37,NAVY,GRAY,12,LINE)
        for i,(y,c,col,num)in enumerate([(31,TEAL,PALE,927),(109,SKY,BLUE,932)]):
            d.chain([(122,70),(140,70),(140,y),(170,y)],c,1.6)
            d.lab(201,y,'是，1' if i else '否，0',59,26,c,col,11,c)
            d.arrow(232,y,256,y,c,1.35)
            d.rect(264,y-24,140,48,col,r=6)
            d.text(334,y-9,str(num)+' 种信',12,c,'Head')
            for j in range(10):d.rect(275+12*j,y+3,9,11,WHITE,c,1)
        d.text(334,70,'每次只走其中一条路',10.2,DIM)
        return d
    if name=='crossingq':
        d=Drawing(154,alt='甲同学拿着 52 和 131，乙同学拿着 131 和 52。原本各答自己刚刚通过的试题。交叉后两人都有一格不够。')
        d.text(75,12,'学生拿到的宽度',11,TEAL,'Head')
        d.text(331,12,'考官要求的门槛',11,SKY,'Head')
        for i,y in enumerate([45,105]):
            t=['52，131','131，52'][i]
            d.lab(75,y,t,122,34,TEAL,PALE,13,TEAL)
            d.lab(331,y,t,122,34,SKY,BLUE,13,SKY)
            d.arrow(140,y,264,y,TEAL,1.3)
            d.arrow(140,y+(1-2*i)*5,264,150-y-(1-2*i)*5,OCH,1.5,6,[4,3])
        d.text(205,143,'先试两格。另两格都填 52。实线原配，虚线交换。',10.7,INK)
        return d
    if name=='sevenplans':
        d=Drawing(170,alt='两路七个点分布在 00、12、13、21、23、31、32。圈出的订单是行 01 配列 23，能接下的是 12、13。')
        for i in range(4):
            d.text(60+35*i,10,i,10.6,SKY,'Head')
            d.text(27,43+33*i,i,11,TEAL,'Head')
            for j in range(4):
                yes=i<=1 and j>=2
                x=60+35*j;y=43+33*i
                d.rect(x-16,y-15,32,30,MILK if yes else GRAY,OCH if yes else LINE,3)
                if (i*10+j)in (0,12,13,21,23,31,32):d.dot(x,y,6.7,OCH if yes else TEAL)
        d.text(293,30,'示例订单',12,INK,'Head')
        d.lab(293,62,'行  0、1     列  2、3',176,30,OCH,MILK,12)
        d.text(293,101,'四个圈定的格子里，',11.2,INK)
        d.text(293,122,'有两个点可以接单。',11.2,INK)
        d.text(293,148,'12     或     13',13,OCH,'Head')
        return d
    if name=='twoledgers':
        d=Drawing(121,alt='蓝册的一张卡是 0012。绿册的两张卡是 3133 与 3332。数字 3 表示星号。')
        for i,(x,t,w,c,z)in enumerate([(67,'蓝册里的卡','0012',SKY,BLUE),(205,'绿册里的卡','3133',TEAL,PALE),(343,'绿册里的卡','3332',TEAL,PALE)]):
            d.rect(x-64,4,128,112,z,r=5)
            d.text(x,21,t,11.1,c,'Head')
            for j,v in enumerate(w):
                d.lab(x-42+28*j,57,v,23,32,c,WHITE,14,c)
            d.text(x,94,'数字和为 3' if not i else '只有一位不填 3',10,c)
        return d
    if name=='plandrawers':
        d=Drawing(137,alt='最后一位是 0、1、2、3 的四屉各放 9、10、10、6 套。若最后一位可用 0 或 3，就打开最少的两屉。')
        for i,n in enumerate([9,10,10,6]):
            x=55+100*i;y=64
            c=TEAL if i in (0,3) else DIM
            d.text(x,11,'末位 '+str(i),10.8,c,'Head')
            d.rect(x-46,y-38,92,75,PALE if i in(0,3) else GRAY,c,4)
            for j in range(n):d.rect(x-32+14*(j%5),y-23+19*(j//5),9,14,WHITE,c,1)
            d.text(x,y+22,str(n)+' 张',11.6,c,'Head')
        d.text(205,122,'末位可选 0 或 3，就开这两屉。共 15 张。',11.2,TEAL,'Head')
        return d
    if name in ('twocores','baregrid'):
        two=name=='twocores'
        t={(0,0),(1,2),(1,3),(2,1),(2,3),(3,1),(3,2)}
        u={(0,0),(0,1),(1,2),(2,0),(2,3),(3,1),(3,3)}
        d=Drawing(168,alt=('T 和 U 重合在 00、12、23、31。另有 01、13、20、21、32、33 各出现一次。' if two else '六点是 01、13、20、21、32、33。行 02 列 23 与行 13 列 01 的两个订单均无点，且不重叠。'))
        for n,(start,pts,c)in enumerate([(45,t,TEAL),(251,u,SKY)] if two else [(48,t^u,TEAL)]):
            if two:d.text(start+43,9,'表 T' if not n else '表 U',11.7,c,'Head')
            for i in range(4):
                d.text(start+i*29,31,i,10.5,DIM,'Head')
                d.text(start-27,55+i*27,i,10.5,DIM,'Head')
                for j in range(4):
                    x=start+j*29;y=55+i*27
                    first=not two and i%2==0 and j>1
                    second=not two and i%2==1 and j<2
                    d.rect(x-13,y-12,26,24,MILK if first else BLUE if second else GRAY,OCH if first else SKY if second else LINE,2.5)
                    if (i,j)in pts:d.dot(x,y,5.2,c)
                    if two and (i,j)in t&u:d.dot(x,y,9,None,OCH,1.4)
            if two:d.text(start+43,159,'七个点，四个圈',10.5,c)
        if not two:
            d.text(92,9,'两表各自独有的点',11,TEAL,'Head')
            for i,(c,z,s)in enumerate([(OCH,MILK,'行 02　列 23'),(SKY,BLUE,'行 13　列 01')]):
                d.lab(303,50+i*47,s,177,33,c,z,12,c)
            d.text(303,138,'两张订单，八个空格。',11,DIM,'Head')
        return d
    raise KeyError(name)
