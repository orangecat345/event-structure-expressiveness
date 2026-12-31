"""Illustrations for the timing case. Time runs left to right in ps."""
from art import Drawing,TEAL,SKY,NAVY,INK,OCH,RED,PALE,BLUE,LINE,GRAY,MILK,WHITE,DIM

def timed(name):
    if name=='gapmeasure':
        d=Drawing(148,alt='上排 I 从负五百亮到负二百零八，J 从零亮到二百九十二。下排 I 从负二百亮到九十二，两路有重叠。')
        def pos(n):return 52+(500+n)*.402
        z=pos(0)
        d.rect(2,1,406,145,GRAY,r=7)
        for t,y in [(-500,14),(-208,14),(0,14),(292,14),(-200,134),(92,134)]:
            d.text(pos(t),y,str(t).replace('-','−'),10,NAVY,'Head')
        for a,t in enumerate([-500,-200]):
            y=34+a*56;x=pos(t);r=pos(t+292)
            d.text(20,y,'I',11.5,TEAL,'Head')
            d.text(20,y+22,'J',11.5,SKY,'Head')
            d.line(40,y,385,y,LINE,.75)
            d.line(40,y+22,385,y+22,LINE,.75)
            d.rect(x,y-8,r-x,16,TEAL,r=2)
            d.rect(z,y+14,pos(292)-z,16,SKY,r=2)
            d.text((x+r)/2,y,292,10,WHITE,'Head')
            d.text((z+pos(292))/2,y+22,292,10,WHITE,'Head')
            if a:
                d.line(x,y+10,x,125,TEAL,.9,[3,3])
                d.line(r,y+8,r,125,INK,1,[2,2])
                d.text(x-17,y+22,'重叠',10,TEAL,'Head')
                d.arrow(x+2,y+22,z-4,y+9,TEAL,1.1,5)
            else:
                d.line(r,y+10,r,y+30,OCH,1)
                d.line(r+1,y+20,z-1,y+20,OCH,.9)
                d.lab((r+z)/2,y+20,'空白',40,18,OCH,MILK,10.5)
        d.line(z,22,z,127,INK,.9,[3,3])
        d.line(12,73,398,73,WHITE,2)
        return d
    if name=='smallcut':
        d=Drawing(140,alt='误差最多零点四时，两段读数之间有缝。误差达到零点五时，两段在三百八十五点五接触。')
        d.rect(2,2,406,136,GRAY,r=6)
        mid=239
        for row,err in enumerate([.4,.5]):
            y=42+60*row
            d.lab(42,y,f'± {err}',57,24,INK,WHITE,11.5)
            d.line(84,y,397,y,LINE,.85)
            for x,c in [(165,TEAL),(313,SKY)]:
                left=x-err*148;right=x+err*148
                d.line(left,y,right,y,c,4)
                for i in [left,right]:d.dot(i,y,4,c)
                d.line(x,y-4,x,y+6,INK,.9)
                d.text(x,y+17,385 if x<mid else 386,10,INK,'Head')
            if not row:
                d.line(mid,y-12,mid,y+14,OCH,1.2,[3,2])
                for sign in (-1,1):
                    x=mid+sign*14.8
                    d.text(x+sign*14,y-19,'385.4' if sign<0 else '385.6',10,NAVY,'Head')
                    d.line(x,y-5,x,y-11,DIM,.75)
            else:
                d.dot(mid,y,4.5,OCH)
                d.text(mid,y-18,'385.5',11,OCH,'Head')
                d.text(mid,y+17,'碰到一起',10,OCH,'Head')
        return d
    if name=='hiding':
        d=Drawing(145,alt='甲乙两笔输入在时刻六百以前始终相同。书签之下只有乙在一千二百时改变数据。')
        d.rect(1,1,408,142,GRAY,r=6)
        pos=lambda t:89+.15*t
        d.rect(pos(600),4,pos(2000)-pos(600)+12,136,MILK,r=3)
        d.text(126,17,'看得见',11,TEAL,'Head')
        d.text(282,17,'书签下的部分',11,OCH,'Head')
        for t in [0,600,1200,2000]:
            x=pos(t)
            d.line(x,28,x,118,OCH if t==600 else LINE,1.2 if t==600 else .8,[3,3])
            d.text(x,129,t,10,INK,'Head')
        for y,title in [(44,'两个请求'),(76,'甲的数据 I'),(105,'乙的数据 I')]:
            d.text(11,y,title,10,NAVY,'Head','left')
        d.chain([(77,51),(89,51),(89,37),(389,37),(389,51),(401,51)],SKY,2,False)
        d.line(77,83,401,83,TEAL,2)
        d.chain([(77,112),(269,112),(269,98),(401,98)],TEAL,2,False)
        d.dot(269,98,3.5,OCH);d.text(250,101,'0',10,TEAL,'Head');d.text(281,87,'1',10,TEAL,'Head')
        return d
    if name=='latepair':
        d=Drawing(147,alt='放大五百九十九到六百零五皮秒。通知同时在六百零一上升。甲和乙的数据分别在六百零三和六百零四下降。')
        d.rect(2,2,406,143,GRAY,r=6)
        pos=lambda t:89+(t-599)*49
        d.rect(71,28,pos(601)-71,107,PALE,r=3)
        for t in range(599,606):
            x=pos(t)
            d.text(x,15,t,10,OCH if t==601 else NAVY,'Head')
            d.line(x,28,x,136,OCH if t==601 else LINE,1.2 if t==601 else .8,[3,3])
        for y,title,col,t,k in [(47,'通知',OCH,601,1),(84,'甲的 I',TEAL,603,-1),(119,'乙的 I',SKY,604,-1)]:
            d.text(16,y,title,11,col,'Head','left')
            x=pos(t)
            d.chain([(72,y+9*k),(x,y+9*k),(x,y-9*k),(398,y-9*k)],col,2,False)
            d.dot(x,y-9*k,3.2,col)
        return d
    if name=='replaygap':
        d=Drawing(169,alt='两路请求都从负一百五十七和零开始，各宽一百二十二。引脚通知从一百零一持续到三百八十。闭环有一百至二百一十四与二百五十八至三百七十二两段。')
        pos=lambda t:84+(t+157)*.55
        d.rect(2,2,406,165,GRAY,r=6)
        for y,lab,col,pulses in [(24,'请求 I',TEAL,[(-157,-35)]),(52,'请求 J',SKY,[(0,122)]),
                    (96,'引脚通知',OCH,[(101,380)]),(139,'闭环通知',OCH,[(100,214),(258,372)])]:
            d.text(10,y,lab,10.6,INK,'Head','left')
            d.line(76,y,246 if y<90 else 399,y,LINE,.85)
            for l,r in pulses:
                d.rect(pos(l),y-8,pos(r)-pos(l),16,col,r=2)
                if y>=90:
                    d.text(pos((l+r)/2),y+17,str(l)+' 至 '+str(r),10,INK,'Head')
                else:d.text(pos((l+r)/2),y,122,10,WHITE,'Head')
        d.line(pos(0),10,pos(0),61,INK,1,[3,3])
        d.line(pos(0),78,pos(0),155,INK,1,[3,3])
        d.text(pos(0),69,'0',10,INK,'Head')
        d.text(84,42,'−157',9.7,TEAL,'Head')
        d.text(pos(-35),42,'−35',9.7,TEAL,'Head')
        d.text(322,24,'两次亮起相隔 157',10,NAVY,'Head')
        d.text(322,52,'中间的空白 35',10,NAVY,'Head')
        d.line(14,77,394,77,WHITE,2)
        return d
    if name=='borrow':
        d=Drawing(107,alt='环与引零相连，引一千二百也与引零相连。环能借用引一千二百的颜色。这里只画有关的两条边。')
        d.rect(2,1,406,104,GRAY,r=6)
        d.line(86,41,210,41,INK,1.8)
        d.line(210,41,329,41,INK,1.8)
        for x,t,c,fill in [(82,'引 1200',SKY,BLUE),(205,'引 0',TEAL,PALE),(328,'环',SKY,BLUE)]:
            d.lab(x,41,t,81,29,c,fill,12,c)
        d.chain([(82,60),(82,80),(328,80),(328,60)],SKY,1.25,True,[4,3])
        d.lab(205,80,'借同一枚章',85,23,SKY,GRAY,10.7)
        d.text(205,13,'这里只画有关的两条线',10,DIM)
        return d
    if name=='beforegate':
        d=Drawing(157,alt='门前的两条支路。引脚台架前段在一百八十九结束，闭环在一百八十二结束。后段都从二百一十五开始。')
        d.rect(1,1,408,155,GRAY,r=5)
        x=lambda t:82+(t-58)*1.06
        d.text(28,16,'门前',10,INK,'Head')
        for t in (58,215):
            d.text(x(t),16,t,10,NAVY,'Head')
            d.line(x(t),26,x(t),124,DIM,.8,[3,3])
        for j,(title,f,z) in enumerate([('引脚',189,346),('闭环',182,339)]):
            y=43+j*57
            d.text(31,y,title,11,INK,'Head')
            d.rect(x(58),y-10,x(f)-x(58),20,TEAL,r=2)
            d.rect(x(215),y-10,x(z)-x(215),20,SKY,r=2)
            d.text((x(58)+x(f))/2,y,'I 的支路',10.3,WHITE,'Head')
            d.text((x(z)+x(215))/2,y,'J 的支路',10.3,WHITE,'Head')
            d.line(x(f),y-11,x(f),y+16,TEAL,.9)
            d.line(x(z),y-11,x(z),y+16,SKY,.9)
            d.text(x(f),y+23,f,10,TEAL,'Head')
            d.text(x(z),y+23,z,10,SKY,'Head')
            d.text((x(f)+x(215))/2,y,'?',12.5,OCH,'Head')
        d.text(205,142,'两盏到达灯在 55 已点齐，图中只画请求的两条支路。',10,DIM)
        return d
    if name=='threebands':
        d=Drawing(102,alt='快冷角闭环，I 提前一百五十六至二百三十八有两段通知，其中一百五十七至二百零八同时满足脉宽检查。')
        d.rect(1,1,408,100,GRAY,r=5)
        d.text(13,19,'I 提前多少',10.2,DIM,'Head','left')
        d.text(396,19,'单位  ps',10,DIM,'Sans','right')
        for j,(t,a,b,col)in enumerate([('两段通知',156,238,OCH),('脉宽达标',157,208,TEAL)]):
            y=43+j*34
            x=lambda v:143+(v-156)*2.72
            d.text(13,y,t,11,col,'Head','left')
            d.line(x(a),y,x(b),y,col,3.1)
            d.dot(x(a),y,4.5,col);d.dot(x(b),y,4.5,col)
            d.text(x(a)-12,y,a,11,col,'Head','right')
            d.text(x(b)+11,y,b,11,col,'Head','left')
        return d
    raise KeyError(name)
