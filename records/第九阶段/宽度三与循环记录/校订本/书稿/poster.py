"""封面图形与书内 A、B、C 事件卡相互对应。"""
from art import *
def jacket(w=499,h=709):
    d=Drawing(h,w,alt='分析事件结构。验券与备杯两张事件卡分路抵达发水卡，再继续成一条脉冲线。')
    deep='#0F3045';bg='#0C2B40';pale='#ECF7F4';chalk='#B7DAD5';jade='#65E3C5';sun='#FFBE62'
    d.rect(0,0,w,h,bg,None,0)
    for i in range(23):
        for j in range(17):
            x=24+20.5*i;y=241+j*20
            if x>=w or y>=h:continue
            d.dot(x,y,.78,'#1B4357' if j%2 else '#235165')
    d.line(42,67,w-42,67,'#588391',.7)
    d.text(43,43,'并发与异步电路',12.5,chalk,'Sans','left')
    d.text(w-43,43,'入门教材    /    研究校订版',10.8,chalk,'Sans','right')
    for j,t in enumerate('分析事件结构'):
        d.text(72+j*70.3,140,t,65.5,jade if j<2 else WHITE,'Head')
    d.text(45,210,'从三张纸片到一条真实的电路波形',18,pale,'Sans','left')
    d.line(0,409,59,409,chalk,2.8)
    for i,(u,v,co) in enumerate([(91,301,jade),(91,517,sun)]):
        d.chain([(58,409),(u,409),(u,v),(281,v),(281,409),(304,409)],co,3.5,True,[8,6] if i else None)
        for a,b in [(u,v),(281,v)]:d.dot(a,b,4.8,bg,co,2.2)
    d.dot(91,409,10,bg,WHITE,2);d.dot(91,409,4.5,WHITE)
    d.dot(281,409,9,bg,WHITE,2);d.dot(281,409,3.6,WHITE)
    for x,y,t,n,color,pic in [(185,301,'A','验券',TEAL,ticket),(185,517,'B','备杯',OCH,cup),(353,409,'C','发水',SKY,stamp)]:
        d.rect(x-43+4,y-50+5,86,100,'#061A2A',None,7)
        d.rect(x-43,y-50,86,100,WHITE,None,7)
        d.text(x-27,y-34,t,12,color,'Head')
        pic(d,x,y-5,1.04,color)
        d.line(x-34,y+16,x+34,y+16,LINE,.7,[2.5,2.5])
        d.text(x,y+33,n,12,color,'Head')
    d.chain([(398,409),(421,409),(421,375),(458,375),(458,409),(w,409)],jade,3.4,False)
    d.dot(420.9,409,3,jade);d.dot(458,409,3,jade)
    d.line(42,h-101,w-42,h-101,'#588391',.7)
    d.text(43,h-69,'Y.jinyu',16.5,WHITE,'Head','left')
    d.text(43,h-42,'LZU Async lab',11.7,chalk,'Sans','left')
    d.text(w-43,h-56,'24 课    /    72 道练习',12.6,pale,'Sans','right')
    return d
