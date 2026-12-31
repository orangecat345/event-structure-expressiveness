"""使用 pypdf 逐段对照两份成品与书稿。"""
from pypdf import PdfReader
from catalog import *
from art import fig
from collections import Counter
import re,hashlib
def normal(s):return re.sub(r'\s+','',flat(str(s)))
def fragments(p):
    for kind,*args in p.blocks:
        if kind in ('p','note','eq','h','hint','url'):yield args[0]
        elif kind in ('sol','q','solhead'):yield args[-1]
        elif kind=='box':yield from args
        elif kind=='tab':
            for row in args[-1]:yield from row
        elif kind=='fig':
            for op in fig(args[0]).actions:
                if op[0]=='text':yield op[3]
        else:raise ValueError(kind)
def compare():
    if not __debug__:raise RuntimeError('请勿关闭断言')
    issues=[]
    for i,(title,count,paper) in enumerate([(BOOK,len(PAGES),False),('随书练习纸',len(CHAPTERS)+18,True)]):
        path=OUT/'pdf'/(title+'.pdf');r=PdfReader(path,strict=True)
        assert len(r.pages)==count and BOOK in r.metadata.title and AUTHOR in r.metadata.author and LAB in r.metadata.author
        assert r.attachments['LICENSE.txt'][0]==(SRC/'LICENSE').read_bytes()
        refs={(p.indirect_reference.idnum,p.indirect_reference.generation) for p in r.pages}
        assert len(refs)==count
        size=(210,297) if paper else (176,250)
        pieces=links=0
        for k,p in enumerate(r.pages,1):
            assert abs(float(p.mediabox.width)*25.4/72-size[0])<.01 and abs(float(p.mediabox.height)*25.4/72-size[1])<.01
            text=normal(p.extract_text())
            assert text and '\ufffd' not in text and '\0' not in text
            if not paper:expected=fragments(PAGES[k-1])
            elif 3<=k<=26:
                n=k-2
                mandatory=[a[-1] for a in KEYS[xref(n)].blocks if a[0]=='q']
                mandatory.extend(label+'第 '+str(serial(f(n)))+' 页' for label,f in [('课本',lref),('原题',xref),('解答',aref)])
                expected=mandatory
            elif k==29:expected=['两根手指查一次表','读完的码','保留 241']
            elif k==30:expected=['用夹子走完两轮','甲入与乙入','第 219 页']
            elif k==31:expected=['两段颜色之间','先到那路','310']
            elif k==32:expected=['关灯要等多久','内圈','第 244 页']
            elif k==33:expected=['消息与借章','引 1200','先回']
            elif k==34:expected=['给一列写评语','49 152','第 244 页']
            elif k==35:expected=['有夹子还是有脉冲','139','第 272 页']
            elif k==36:expected=['给一批作保证','宽度之和','第 272 页']
            elif k==37:expected=['传信前先折纸','U 的分界','第 272 页']
            elif k==38:expected=['七个点和两条预算','全库总和','第 272 页']
            elif k==39:expected=['翻一张纸片','再来 I','第 316 页']
            elif k==40:expected=['用三张票找出五码','C 后','第 316 页']
            elif k==41:expected=['送出一张写着数的纸条','255 倍 R','第 316 页']
            elif k==42:expected=['两份名单查回一张卡','两张丙','第 318 页']
            else:expected=[]
            for frag in expected:
                pieces+=1
                if normal(frag) not in text:issues.append((title,k,str(frag)[:50]))
            for ref in p.get('/Annots',[]):
                annotation=ref.get_object()
                if '/Dest' in annotation:
                    target=annotation['/Dest'][0]
                    assert (target.idnum,target.generation) in refs
                    links+=1
        print(title,count,'页',pieces,'处文字或页码',links,'条内部链接')
    if issues:raise RuntimeError((len(issues),issues[:14]))
if __name__=='__main__':compare()
