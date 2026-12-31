"""第 35–38 页留给双人练习。"""
def exchange(c):
    from workbook import X,MW,PW,header_sheet,template
    from typeset import printtext,para,line,rect,TEAL,SKY,INK,DIM,PALE,GRAY,WHITE
    def head(i,name):
        k='exchange'+str(i)
        c.bookmarkPage(k);c.addOutlineEntry(name,k,0)
        header_sheet(c,name,'交付 '+str(i))
    def cap(y,t):printtext(c,X,y,t,12.6,TEAL,'Head')
    def intro(y,t):para(c,X,y,t,MW,12.1,19.6)
    def lines(y,n=1):
        for i in range(n):line(c,X,y+32*i,PW-X,y+32*i,DIM,.55)
    def end(s):
        printtext(c,X,764,'课本第 '+s+' 页    /    需要核对时，再翻第 272 页。请圈起你修改过的答案。',10.6,DIM)
        c.showPage()
    head(1,'有夹子还是有脉冲')
    intro(110,'第一题。引脚台架，慢冷角，J 亮 131 皮秒，I 和 J 同时到。写入 I 标志要至少 47 皮秒，沿 I 链送出脉冲要至少 76 皮秒。先盖住课本。')
    cap(171,'一　每一栏都要判断。请圈出最能说明两件事不同的那行。')
    template(c,X,190,MW,['I 宽度','标志写入吗','I 链有脉冲吗','J 链有脉冲吗','我的理由'],[1,1.4,1.6,1.6,2.3],3,42)
    for i,x in enumerate([46,47,76]):printtext(c,X+20,243+42*i,x,12,INK)
    cap(383,'二　I 亮 47 时，只有一条链带来脉冲。谁帮了忙？')
    intro(407,'在每一行画一段高电平。写不出数字的地方先画空框。已知 J 链在 511 到 666，通知上升再等 90，下降再等 75。')
    for i,t in enumerate(['I 链','J 链','通知']):
        y=489+i*57;printtext(c,X,y,t,11.3,TEAL,'Head')
        line(c,X+65,y+12,PW-X,y+12,DIM,.7)
        for j in range(6):
            a=X+71+81*j
            line(c,a,y+12,a,y+17,INK,.7)
            printtext(c,a,y+26,500+50*j,9.7,DIM,'Sans','center')
    cap(670,'三　接收要求至少 139 皮秒。这次够吗？把减法写下来。')
    lines(716)
    end('245、246')
    head(2,'给一批作保证')
    intro(108,'第二、三题。请和同桌分工。检查员每次只看一行。设计员要为整张表负责。交换身份再做一遍。')
    cap(166,'一　I 宽 131，J 宽 130。高脉宽至少要有 139 皮秒。')
    template(c,X,189,MW,['I 早到','通知起点','通知结束','高脉宽','这一笔够不够'],[1,1.2,1.2,1.2,1.9],3,37)
    for i,(a,b) in enumerate([(601,740),(601,739),(600,740)]):
        for x,val in [(14,i),(92,a),(184,b)]:printtext(c,X+x,240+i*37,val,11.5,INK)
    cap(358,'二　如果允许早到 0 至 2，能保证整批通过吗？请给证据。')
    lines(402)
    cap(439,'三　U 和 V 都是 85，D 是 154。两边各至少亮多久？')
    intro(463,'原件分别满足两套路径。照课本第 249 到 251 页，在下表里把两种收费方式各算一遍。')
    template(c,X,516,MW,['谁出 2','最小 X','最小 Y','宽度之和','左一元，右两元'],[1.2,1.05,1.05,1.5,2.4],2,41)
    for i,t in enumerate(['左边','右边']):printtext(c,X+14,569+41*i,t,11.3,INK)
    cap(655,'四　两种收费选出的方案一样吗？为什么只看两行？')
    lines(694,2)
    end('247、249 至 251')
    head(3,'传信前先折纸')
    intro(110,'第四题。按中间虚线向后折。两人各拿一面。右边先报“U 是否大于 98”，左边按规则回信。揭开以后，再一起核对。')
    mid=PW/2
    line(c,mid,169,mid,420,DIM,.8,[4,3])
    for i,(side,cap0,arr) in enumerate([('左边','X',[65,131,132,132]),('右边','Y',[131,131,52,52])]):
        x=X+(MW/2+10)*i
        printtext(c,x,173,side,12.4,TEAL,'Head')
        template(c,x,190,MW/2-10,['机号',cap0,'卡号'],[1,1.2,1.2],4,31)
        for j,a in enumerate(arr):
            printtext(c,x+18,236+j*31,'一二三四'[j],11.4,INK)
            printtext(c,x+94,236+j*31,a,11.4,INK)
        printtext(c,x,378,'我能担保 I 早到               皮秒'if not i else 'U 是 98，V 是 85，D 是 141',10.8,DIM)
        line(c,x,413,x+MW/2-10,413,DIM,.6)
    cap(455,'一　两人把答案合起来。三关分别是怎样查的？')
    lines(493,2)
    cap(565,'二　把 U 的分界挪一格，回信还装得下吗？')
    template(c,X,586,MW,['U 的分界','85 到此共几档','第一组有几种信','十位够不够'],[1.1,1.8,1.8,1.4],3,33)
    for i,t in enumerate([98,99,100]):printtext(c,X+23,633+33*i,t,11.7,INK)
    end('253 至 258')
    head(4,'七个点和两条预算')
    intro(109,'第五、六题。照第 264 页把七个点点在左图。右图只画六个，少画第 3 行第 1 列的点。试在右图圈出一对行、一对列，让四个交点全落空。')
    for i in range(2):
        x=X+55+i*265
        printtext(c,x+67,172,'七点原图' if i==0 else '少一点',12,TEAL,'Head','center')
        for j in range(4):
            printtext(c,x+18+36*j,202,j,11,SKY,'Head','center')
            printtext(c,x-21,237+36*j,j,11,TEAL,'Head','center')
            for k in range(4):rect(c,x+36*k,218+36*j,36,36,None,DIM,0,.58)
    cap(393,'一　哪张订单接不了？请写出两对代号。')
    lines(432)
    cap(467,'二　最少两屉共 15 张，第三屉有 10 张。总数能是 34 吗？')
    lines(504)
    cap(544,'三　上限分别是 47 和 46 时，各圈出全库总和最小的合格行。')
    template(c,X,570,MW,['单套最高','全库总和','单套上限 47','单套上限 46'],[1.1,1.2,1.4,1.4],3,37)
    for j,(p,q)in enumerate([('45.864','1412.964'),('46.998','1391.418'),('47.124','1374.408')]):
        printtext(c,X+24,620+j*37,p,11.4,INK)
        printtext(c,X+132,620+j*37,q,11.4,INK)
    end('264、267、268')
