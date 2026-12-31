"""自包含网页读本。正文、双向页码、题目和解答与 PDF 共源。"""
from catalog import *
from art import fig,UNIT,TINT
from poster import jacket
from html import escape as esc
import json
from checkpoint import quiz
LABS=[
('p01','让三个事件动起来'),('ex02','哪些照片真的能摆出'),('delayed','用同一段后续试两次'),('paths','改变灯的数量'),
('write','给来过的人留个记号'),('p06','替报到机选窗口'),('clocktable','换一组交棒时间'),('condition','总成绩怎样藏住差异'),
('read','给柜台开窗'),('pentagon','亲手涂一个五环'),('split','两条路能否回到同一码'),('budget','码数预算与记录宽度'),
('support','混合三站的两种规则'),('eight','查一张牌管哪些格子'),('roots','从两个起点走同一条路'),('parity','翻名字，查四个角'),
('dynamic','试着改动一根箭头'),('project','请一个值班员找错'),('four','亲手接班，别丢下一张便条'),('phase','翻三枚相位牌'),
('wmstates','两路会合时送谁的数'),('hold','让两次 10 说出不同答案'),('pulseif','拖动时差，听几次铃'),('choose','给工程方案定入选条件')]
LABMAP={k:(i,t) for i,(k,t) in enumerate(LABS,1)}
BENCH={'jtable':'自己走一张表','jswap':'从复位走到两个末码','jlight':'给窗口加灯，试着订预算','jtapes':'用相同的三张纸带找齐五个码','jpairs':'把三行末码改一改','jrelay':'轮流翻卡，留住一枚夹子','jrare':'七问之内，能找出结果吗','jtime':'换一种时差，读真实仿真区间'}
BENCH.update({'vtrack':'换一把更细的尺','vfour':'自己挑三问','vclock':'拉开时间线上的书签','vprice':'先回消息，划算吗','vmatch':'把两张波形摆在一起','vdoor':'算一算灯能不能灭','vchoice':'在同一张输入表上选电路'})
BENCH.update({'mslip':'按多久才能留下记号','mskew':'哪一笔会推翻承诺','mwidth':'替两边算出最省的宽度','mtip':'用十一位把话说完','mgeneral':'给更多机器准备信封','mbudget':'从八列里选出两列','mbox':'用七个点接三十六张订单','mstar':'拿一张订单去翻四本册子','mcommon':'擦去重合，再补一个点'})
BENCH.update({"npress":"试一次重复的 I","nthree":"三个人，几种读数","nsix":"重排六张票，比较两种接线","ncount":"分出第一组，查余下的价钱","ndata":"一张纸条能配哪些控制码","nfour":"送数的人和谁一组","nfinish":"保管到取走还是归还","nconstruct":"从五份名单找回一张卡","ncut":"把两张丙摆回格子","ncost":"先定上限，再逐张计价","nswap":"交换相同的名单","nxrate":"换一个份数，找出跨界的那一步"})
def inline(text):
    s=esc(text)
    s=re.sub(r'\*\*(.+?)\*\*',r'<strong>\1</strong>',s)
    return re.sub(r'\[\[(.+?)\]\]',lambda m:f'<a class="ref" href="#{key(m[1])}">第 {serial(m[1])} 页</a>',s)
def act(k,t,cl='',more=''):
    return f'<a href="#{key(k)}" class="{cl}" {more}>{esc(t)}</a>'
def blocks(p):
    items=[];num=p.lesson
    for k,*a in p.blocks:
        if k=='p':items.append('<p>'+inline(a[0])+'</p>')
        elif k=='h':items.append('<h3>'+inline(a[0])+'</h3>')
        elif k=='note':items.append('<p class="note">'+inline(a[0])+'</p>')
        elif k=='eq':items.append('<div class="eq">'+inline(a[0])+'</div>')
        elif k=='url':items.append('<a class="external" href="'+esc(a[1])+'" target="_blank" rel="noreferrer noopener">'+inline(a[0])+' ↗</a>')
        elif k=='fig':
            d=fig(a[0]);items.append('<figure><button class="diagram" type="button" aria-label="放大图，'+esc(d.alt)+'">'+d.svg()+'</button></figure>')
        elif k=='tab':
            out='<div class="scroll"><table>'
            for r,row in enumerate(a[1]):
                kind='th' if not r else 'td'
                out+=('<thead>' if not r else ('<tbody>' if r==1 else ''))+'<tr>'+''.join('<'+kind+'>'+inline(x)+'</'+kind+'>' for x in row)+'</tr>'+('</thead>' if not r else '')
            items.append(out+'</tbody></table></div>')
        elif k=='box':
            warm=a[0] in ['动手','想一想','易错处','再试','再试一次','先猜','跟着做','停一下','试一试']
            items.append('<aside class="notice'+(' warm' if warm else '')+'"><b>'+esc(a[0])+'</b><div>'+inline(a[1])+'</div></aside>')
        elif k=='q':
            q,question=a;qid=f'Q{num:02d}-{q}'
            sol=ANSWERS[num][int(q)-1][1]
            items.append(f'<div class="problem"><div class="asked"><span class="num">{q}</span><div>{inline(question)}</div></div><textarea rows="3" aria-label="第 {num} 课第 {q} 题作答" data-q="{qid}" placeholder="写下做法，或在纸上试一遍。"></textarea><details class="solve"><summary>查看这道题的解法</summary><div>{inline(sol)}</div></details></div>')
        elif k=='hint':items.append('<details class="hint"><summary>卡住了，给我一个提示</summary><div>'+inline(a[0])+'</div></details>')
        elif k=='solhead':
            num=a[0];items.append('<h3>'+esc(short(num)+'　'+a[1])+' '+act(xref(num),'回到练习','small')+'</h3>')
        elif k=='sol':items.append(f'<div class="asked"><span class="num">{a[0]}</span><div>{inline(a[1])}</div></div>')
    return ''.join(items)
def toc(p):
    half=p.key=='toc1'
    out=''
    for u in (range(1,4) if half else range(4,7)):
        out+='<div class="tocpart"><h3>'+unitname(u)+'　'+unitlabel(u)+'</h3>'
        out+='<div class="note">'+UNITS[u-1][1]+'</div>'
        for n in range(4*u-3,4*u+1):
            out+='<div class="tocrow">'+act(lref(n),f'{n:02d}　{KEYS[lref(n)].title}')+act(xref(n),'练习','small')+'</div>'
        out+='</div>'
    if not half:out+='<div class="tocpart"><h3>研究补课</h3>'+''.join('<div class="tocrow">'+act(p.key,p.title)+act(p.key,str(p.no),'small')+'</div>'for p in PAGES if serial('jtable')<=p.no<serial('end'))+'</div>'
    return out
def article(p):
    u=p.unit or 1;title=p.title
    if p.kind=='cover':
        return '<section class="leaf cover" id="cover" data-number="1"><div class="coverart">'+jacket().svg()+'</div><div class="covercta"><h1>分析事件结构</h1><p>拿三张纸片就能开始。按动手台试一遍，做一道当堂自测，再用三道纸笔题把道理讲清楚。遇到困难可以看提示。</p><div class="navrow">'+act('p01','开始第 1 课','primary')+act('guide','先看看读法')+act('jtable','研究补课')+'</div><div class="saved" id="continue"></div><div class="note">离线可用　·　24 课　·　24 道自测　·　另附 36 个研究实验</div></div></section>'
    tag='入门准备' if p.no<5 else '书后查阅'
    if p.kind=='toc':tag='全书目录';title='第一至三单元' if p.key=='toc1' else '第四至六单元'
    elif serial('nstart')<=p.no<serial('end'):tag='研究补课　 /　'+('一格能做什么' if p.no<serial('nthree') else '从码数看接线' if p.no<serial('ndata') else '交走一份数据' if p.no<serial('ndesk') else '五路怎样组合' if p.no<serial('nswap') else '重排与长期成本' if p.no<serial('ntest') else '核对自己的解法')
    elif serial('mslip')<=p.no<serial('end'):tag='研究补课　 /　'+('从一笔到一批' if p.no<serial('mteam')else '两人合答一道题' if p.no<serial('mbudget')else '交付前怎样选'if p.no<serial('moverlap')else '选读　两张表叠起来')
    elif serial('vspace')<=p.no<serial('end'):tag='研究补课　 /　'+('量一段空白' if p.no<serial('vearly') else '最晚何时能答' if p.no<serial('vmatch') else '把两个台架对齐')
    elif serial('jtable')<=p.no<serial('end'):tag='研究补课　 /　'+('一张表里的分离' if p.no<serial('jlogs') else '三张纸带里的次序' if p.no<serial('jpairs') else '从先后到时间')
    elif p.kind=='answer':tag='解题过程'
    elif p.lesson:tag=unitname(p.unit)+'　'+unitlabel(p.unit)+'　 /　'+short(p.lesson)+('　练习' if p.kind=='test' else '')
    elif p.no>=serial('exam') and p.no<serial('rounding'):tag='结业挑战'
    elif serial('rounding')<=p.no<serial('index'):tag='证明选读'
    if '　' in title and title.startswith(('证明选读','结业挑战','核对交图','词语表','研究材料','原始资料','工程材料')):
        tag,title=title.split('　',1)
    s=f'<section class="leaf" id="{p.key}" data-number="{p.no}" style="--accent:{UNIT[u-1]};--tint:{TINT[u-1]}">'
    s+=f'<div class="tag"><span>{esc(tag)}</span><span>课本 {p.no}</span></div><h1>{esc(title)}</h1>'
    if p.lesson and p.kind!='answer':
        s+='<div class="jump">'+act(LABS[p.lesson-1][0],'动手台','shortcut','data-labjump="1"')+act(xref(p.lesson),'当堂自测','shortcut','data-checkjump="1"')+act(xref(p.lesson),'练习')+act(aref(p.lesson),'解答')+'</div>'
    if p.key in BENCH:
        s+='<div class="jump"><a href="#do-'+p.key+'" class="shortcut">动手试一试</a>'+act(p.key[0]+'test','练习')+act(p.key[0]+'answer','解答')+'</div>'
    s+=toc(p) if p.kind=='toc' else blocks(p)
    if p.key in BENCH:
        s+=f'<section class="bench" id="do-{p.key}" aria-label="{BENCH[p.key]}"><div class="brow"><span>研究实验　{list(BENCH).index(p.key)+1:02d}</span><button type="button" class="again">重来</button></div><h3>{BENCH[p.key]}</h3><div class="inside"></div></section>'
    if p.key in LABMAP:
        n,t=LABMAP[p.key]
        s+=f'<section class="lab" id="lab{n}" data-lab="{n}"><div class="labtitle"><span>动手台　{n:02d}</span><button type="button" data-reset="{n}">重来</button></div><h3>{t}</h3><div class="bodylab"></div></section>'
    if p.kind=='test':s+=quiz(p.lesson)+'<button class="notedl" type="button" data-export="1">导出已写的作答</button><p class="small" id="note'+str(p.lesson)+'">作答仅保存在这台设备当前浏览器中。建议在离开前导出。</p>'
    if p.key=='end':s+='<details><summary>阅读原项目许可全文</summary><pre>'+esc((SRC/'LICENSE').read_text('utf8'))+'</pre></details>'
    s+='</section>'
    return s
def side():
    s='<div class="firstlinks">'+act('cover','封面')+act('guide','读法')+act('language','符号')+act('toc1','目录')+'</div>'
    for u in range(1,7):
        s+=f'<div class="unitgroup"><div class="unitname" style="color:{UNIT[u-1]}">'+unitname(u)+'　'+unitlabel(u)+'</div>'
        for n in range(4*u-3,u*4+1):
            s+=act(lref(n),f'{n:02d}   {KEYS[lref(n)].title}','side-link',f'data-chapter="{n}"')
        s+='</div>'
    s+='<div class="unitgroup"><div class="unitname">复习与检索</div>'
    for k,t in [('exam','结业挑战'),('teach','十分钟小课'),('ans01','逐题解答'),('rounding','证明选读'),('index','术语与页码'),('sources','资料与证据'),('end','结语与许可')]:s+=act(k,t,'side-link')
    s+='</div><div class="unitgroup"><div class="unitname">研究补课</div>'
    for k,t in [('jtable','从一条箭头到五份'),('jlogs','三台的价目表'),('jswap','只交换两张回执'),('jlight','再多报一盏灯'),('jtapes','60 步换序实验'),('jpairs','先后问几对'),('jrelay','夹子接力'),('jgrid','不逐条枚举怎样数'),('jrare','用七问找答案'),('jtime','查真实时差记录'),('jtest','练习与解答'),('vspace','两次亮起之间'),('vtrack','换一把刻度尺'),('vfour','四张卡与三问'),('vclock','提前知道最终位'),('vtable','十六条分界'),('vprice','先回一句话'),('vmatch','两台架的对照'),('vdoor','门前与门后'),('vchoice','按要求选电路'),('vtest','时差练习与解答'),('mslip','门卫与两枚夹子'),('mskew','两端点之间'),('mjudge','配一对卡'),('mwidth','替两边省力'),('mteam','合答一道题'),('mtip','同桌先问一句'),('mgeneral','数一数记录'),('mbudget','只存两件'),('mbox','七个点接订单'),('mstar','翻两本册子'),('mproof','四路为什么要 35 套'),('mtest','交付练习与解答'),('moverlap','把两张表叠起来'),('mcommon','试着补洞'),('mfive','五路能算到哪一步'),('mforty','给四十路省一位'),('nstart','先给两个人一张纸'),('npress','重复算几次'),('none','一格的四种写法'),('nthree','三人为什么要五码'),('nsix','六路怎样接'),('ngap','从价格反推接线'),('ndata','带一个数来'),('nfour','三种接法谁最省'),('nfinish','交付与归还'),('nbuild','回到程序和事件图'),('nconstruct','八十五张卡'),('ncut','交叉处的两张丙'),('nfail','七十七为何不够'),('ngrid','十六格的图'),('ncost','两项面积'),('nswap','换路要不要多付'),('nrate','六张名单算增长'),('nxrate','看见下界多一位'),('ntest','接线练习与解答'),('nnext','备库练习与解答')]:
        s+=act(k,t,'side-link')
    return s+'</div>'
def generate():
    catalog=[dict(k=p.key,n=p.no,l=p.lesson,t=p.title,a=p.kind) for p in PAGES]
    raw=(SRC/'reader.tpl').read_text('utf8')
    content={'style':(SRC/'reader.css').read_text('utf8'),'sidebar':side(),'pages':''.join(map(article,PAGES)),'meta':json.dumps(catalog,ensure_ascii=False),'labs':(SRC/'coder.js').read_text('utf8')+'\n'+(SRC/'activities.js').read_text('utf8'),'engine':(SRC/'reader.js').read_text('utf8')}
    for k,v in content.items():raw=raw.replace('%%'+k+'%%',v)
    raw=raw.replace('英文许可全文附在 PDF 附件和随书源文件中。','英文许可全文可在本页下方展开，PDF 另附原文。')
    raw=raw.replace('%%research%%',(SRC/'research.js').read_text('utf8'))
    raw=raw.replace('%%timed%%',(SRC/'timed.js').read_text('utf8'))
    raw=raw.replace('%%exchange%%',(SRC/'exchange.js').read_text('utf8')+'\n'+(SRC/'part.js').read_text('utf8'))
    import lzma
    verified=json.loads(lzma.decompress((SRC/'seven.json.xz').read_bytes()))
    game=(SRC/'seven.js').read_text('utf8').replace('%%trees%%',json.dumps({k:r['strategy']for k,r in verified.items()},separators=(',',':')))
    raw=raw.replace('%%seven%%',game)
    for k,f in [('machines','研究实验.json'),('timecase','时差数据.json'),('timegrid','时差复验.json'),('exchangeData','交付数据.json'),('partData','分组与备卡.json')]:
        raw=raw.replace('%%'+k+'%%',json.dumps(json.loads((SRC/f).read_text('utf8')),ensure_ascii=False,separators=(',',':')))
    filename=OUT/'分析事件结构·互动读本.html'
    filename.write_text(raw,encoding='utf8')
    print(filename.name,len(raw),'characters')
if __name__=='__main__':generate()
