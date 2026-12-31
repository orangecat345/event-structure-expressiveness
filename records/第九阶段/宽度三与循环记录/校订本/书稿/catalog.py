"""读取教学原稿。每个二级标题切换到一个新学习页。"""
from pathlib import Path
from dataclasses import dataclass,field
from review import FEEDBACK
from itertools import groupby
import re,os
SRC=Path(__file__).resolve().parent
ROOT=SRC.parent
OUT=ROOT/'output'
TMP=ROOT/'tmp'/'pdfs'
TMP.mkdir(exist_ok=True,parents=True)
(OUT/'pdf').mkdir(exist_ok=True,parents=True)
BOOK='分析事件结构'
AUTHOR='Y.jinyu'
LAB='LZU Async lab'
UNITS=[
('看见先后','从桌上的三张卡，画出一张能推演的图。'),
('给规则加条件','改变记忆、钟表和抽签规则，看答案怎样变。'),
('计算记忆','学会用两条走法，证明少一个码就会出错。'),
('一起做许多份','从一张小表走进张量、渐近谱和局部配对。'),
('从行为找分工','比较模型，推导一个能周转的单槽缓冲器。'),
('让电路经受检验','从两路会合出发，追查一对输入为何发了两次。')]
NUM='〇一二三四五六七八九十'
@dataclass
class Page:
    key:str
    title:str
    lesson:int=0
    kind:str='body'
    blocks:list=field(default_factory=list)
    no:int=0
    @property
    def unit(self): return (self.lesson-1)//4+1 if self.lesson else 0
    def add(self,k,*items): self.blocks.append((k,*items))
def parse(file):
    pages=[];sol=[]; p=None; num=0; q=False
    for raw in file.read_text(encoding='utf-8-sig').splitlines():
        line=raw.strip()
        if not line or line.startswith('//'): continue
        if line=='%%': q=True;continue
        if line.startswith('! '):
            assert q
            sol.append(tuple(t.strip() for t in line[2:].split('|',1)));continue
        if line[:2]=='# ':
            n,ti=line[2:].split(' ',1);num=int(n)
            p=Page('p'+n,ti,num,'open');pages.append(p);continue
        if line[:3]=='## ':
            k,ti=line[3:].split(' ',1)
            p=Page(k,ti,num,'test' if re.fullmatch(r'ex[0-9]{2}',k) else ('back' if not num else 'body'));pages.append(p);continue
        if line.startswith('### '): p.add('h',line[4:])
        elif line.startswith('@ '): p.add('fig',line[2:])
        elif line.startswith('= '): p.add('eq',line[2:])
        elif line.startswith('> '): p.add('box',*(a.strip() for a in line[2:].split('|',1)))
        elif line.startswith('? '): p.add('q',*(a.strip() for a in line[2:].split('|',1)))
        elif line.startswith('~ '): p.add('hint',line[2:])
        elif line.startswith('+ '): p.add('note',line[2:])
        elif line.startswith('& '): p.add('url',*(a.strip() for a in line[2:].split('|',1)))
        elif line.startswith('|'):
            items=[s.strip() for s in line.strip('|').split('|')]
            if not p.blocks or p.blocks[-1][0]!='tab':
                titles=[s.split('^',1) for s in items]; weights=[float(t[1]) if len(t)>1 else 1 for t in titles]
                p.add('tab',weights,[[t[0] for t in titles]])
            else:
                assert len(items)==len(p.blocks[-1][1]),items
                p.blocks[-1][2].append(items)
        else: p.add('p',line)
    return pages,sol
def gather():
    chapters={};keys={}; answers={};front=[];back=[]
    for file in sorted((SRC/'正文').glob('*.md')):
        pp,ans=parse(file)
        if not pp: continue
        n=pp[0].lesson
        if n:
            assert len(ans)==3 and len([b for b in pp[-1].blocks if b[0]=='q'])==3,(n,ans)
            assert pp[-1].key=='ex%02d'%n
            chapters[n]=pp;answers[n]=ans
        elif file.name.startswith('00'): front+=pp
        else:back+=pp
    pages=[Page('cover',BOOK,kind='cover')]+front
    for i in [1,2]: pages.append(Page(f'toc{i}','目录',kind='toc'))
    for n in chapters: pages+=chapters[n]
    for n in list(chapters)[::2]:
        pair=[j for j in [n,n+1] if j in chapters]
        ap=Page('ans%02d'%n,f'第 {n}、{n+1} 课',n,'answer')
        for j in pair:
            ap.add('solhead',j,chapters[j][0].title)
            for label,ans in answers[j]:ap.add('sol',label,ans)
            ap.add('box','再试',FEEDBACK[j])
        pages.append(ap)
    pages+=back
    for i,p in enumerate(pages,1):
        assert p.key not in keys,p.key
        p.no=i;keys[p.key]=p
        if p.kind=='answer':keys['ans%02d'%(p.lesson+1)]=p
    return pages,keys,chapters,answers
PAGES,KEYS,CHAPTERS,ANSWERS=gather()
def key(k):return KEYS[k].key
def serial(k):return KEYS[k].no
def lref(n):return 'p%02d'%n
def aref(n):return 'ans%02d'%n
def xref(n):return 'ex%02d'%n
def unitname(u):return '第'+NUM[u]+'单元'
def unitlabel(u):return UNITS[u-1][0]
def short(n):return '第 %d 课'%n
def flat(s):
    return re.sub(r'\[\[(.+?)\]\]',lambda m:'第 %d 页'%serial(m[1]) if m[1] in KEYS else '第 ? 页',s).replace('**','')
if __name__=='__main__':
    print(f'{len(CHAPTERS)} lessons, {len(PAGES)} pages')
    print(''.join(p.key+' ' for p in PAGES))
