/* 《分析事件结构》离线阅读。仅由读者主动打开出处或导出文件。 */
(function(){
'use strict';
const $=s=>document.querySelector(s), all=s=>Array.from(document.querySelectorAll(s)),el=id=>document.getElementById(id);
const meta=new Map(pages.map(p=>[p.k,p])), view=el('manuscript'), key='aes-study-1/';
let here=null,part=null,canSave=true,noticeTimer=0;
function get(k,d){try{const a=localStorage.getItem(key+k);return a===null?d:JSON.parse(a)}catch(_){canSave=false;return d}}
function keep(k,v){try{localStorage.setItem(key+k,JSON.stringify(v));return true}catch(_){canSave=false;return false}}
const saved=get('page','cover'), start=meta.get(saved);
let marks=get('marks',[]);if(!Array.isArray(marks))marks=[];
marks=marks.filter(m=>meta.has(m));
function link(id,t,cls){
  const a=document.createElement('a');a.href='#'+id;a.textContent=t;if(cls)a.className=cls;return a;
}
function say(s){el('status').textContent=s;clearTimeout(noticeTimer);noticeTimer=setTimeout(()=>{el('status').textContent=''},4000)}
function font(n){n=Math.min(27,Math.max(15,n));document.documentElement.style.setProperty('--body',n+'px');keep('font',n);el('smaller').disabled=n===15;el('larger').disabled=n===27}
function size(){return Math.round(parseFloat(getComputedStyle(document.documentElement).getPropertyValue('--body')))}
let preference=get('font',null);if(Number.isFinite(preference))font(preference);
el('smaller').onclick=()=>font(size()-1);el('larger').onclick=()=>font(size()+1);
const small=window.matchMedia('(max-width:855px)');
function menu(value){
  const mobile=small.matches;
  document.body.classList.toggle('navigating',mobile&&value);
  document.body.classList.toggle('hideleft',!mobile&&!value);
  $('.shade').hidden=!mobile||!value;
  el('menu').setAttribute('aria-expanded',String(value));
}
menu(!small.matches);
el('menu').onclick=()=>menu(el('menu').getAttribute('aria-expanded')!=='true');
$('.shade').onclick=()=>menu(false);
if(small.addEventListener)small.addEventListener('change',()=>menu(!small.matches));
function label(p){return p.a==='toc'?(p.k==='toc1'?'目录 · 第一至三单元':'目录 · 第四至六单元'):p.a==='answer'?'解题过程 · '+p.t:p.a==='open'?'第 '+p.l+' 课　'+p.t:p.t}
function bookmarks(){
  const b=el('bookmarks');b.replaceChildren();
  if(marks.length){
    const det=document.createElement('details');det.className='marklist';
    const s=document.createElement('summary');s.textContent='我的书签　'+marks.length;det.append(s);
    marks.map(k=>meta.get(k)).sort((a,b)=>a.n-b.n).forEach(p=>det.append(link(p.k,p.n+'　'+label(p),'hit')));
    b.append(det);
  }
  const has=here&&marks.includes(here.k);
  el('mark').textContent=has?'已标记':'书签';el('mark').setAttribute('aria-pressed',String(!!has));
  el('mark').title=has?'取消本页书签':'加一个书签';el('mark').classList.toggle('set',!!has);
}
el('mark').onclick=()=>{
  const has=marks.includes(here.k);
  marks=has?marks.filter(k=>k!==here.k):marks.concat(here.k);
  if(!keep('marks',marks))say('浏览器未开放本地保存。书签只在本次打开时保留。');
  else say(has?'已移除书签。':'已加入目录上方的“我的书签”。');
  bookmarks();
};
let lastRead=start;
function showContinue(){
  const c=el('continue');c.replaceChildren();
  if(lastRead&&lastRead.k!=='cover')c.append(link(lastRead.k,'继续读第 '+lastRead.n+' 页　'+label(lastRead)));
}
const leaves=all('.leaf');
const full=pages.map(p=>{
  const section=el(p.k);
  return {p:p,txt:(label(p)+' '+Array.from(section.querySelectorAll('p,h3,.asked,.eq,.notice,.scroll,.note,details.hint,.external')).map(x=>x.textContent).join(' ')).replace(/\s+/g,' ')};
});
function search(){
  const q=el('query').value.trim().toLowerCase(),dest=el('hits');dest.replaceChildren();
  $('.sidelist').hidden=!!q;el('bookmarks').hidden=!!q;el('learning').hidden=!!q;
  el('sidebar').scrollTop=0;
  if(!q)return;
  const num=q.match(/^(?:第\s*)?([0-9]+)\s*页?$/),lesson=q.match(/^(?:第\s*)?([0-9]+)\s*课$/);
  const results=full.filter(o=>num?o.p.n===Number(num[1]):lesson?o.p.l===Number(lesson[1]):o.txt.toLowerCase().includes(q));
  const note=document.createElement('p');note.className='searchnote';
  note.textContent=results.length?'找到 '+results.length+' 页':'还没找到。试试“先后”“发水”或课本页码。';dest.append(note);
  for(const r of results){
    const i=Math.max(0,r.txt.toLowerCase().indexOf(q));
    const h=link(r.p.k,r.p.n+'　'+label(r.p),'hit'),t=document.createElement('small');
    t.textContent=(i>12?'…':'')+r.txt.slice(Math.max(i-12,0),i+40)+(i+40<r.txt.length?'…':'');
    h.append(t);dest.append(h);
  }
}
el('query').addEventListener('input',search);
el('query').addEventListener('keydown',e=>{
  if(e.key==='Enter'&&!e.isComposing&&$('#hits a'))$('#hits a').click();
  if(e.key==='Escape'){el('query').value='';search()}
});
function chapterNav(p){
  const nav=el('chapnav');nav.replaceChildren();
  if(p.l&&p.a!=='answer'){
    const title=document.createElement('span');title.className='sectlabel';title.textContent='本课各页';nav.append(title);
    pages.filter(x=>x.l===p.l&&x.a!=='answer').forEach(x=>{
      const a=link(x.k,x.a==='test'?'练习':String(x.n),x===p?'on':'');
      a.setAttribute('aria-label','第 '+x.n+' 页，'+x.t);a.title=x.t;if(x===p)a.setAttribute('aria-current','page');nav.append(a);
    });
  }
  if(p.n>=200&&p.n<=219){
    for(const [k,t] of [['jtable','查表'],['jlogs','查价'],['jswap','交换'],['jpairs','提问'],['jrelay','夹子'],['jtime','时差'],['jtest','练习'],['janswer','解答']])
      nav.append(link(k,t,p.k===k?'on':''));
  }
  if(p.n>=220&&p.n<=244){
    for(const [k,t] of [['vspace','空白'],['vtrack','刻度'],['vfour','三问'],['vclock','时刻'],['vprice','回话'],['vmatch','对照'],['vdoor','波形'],['vchoice','选择'],['vtest','练习'],['vanswer','解答']])
      nav.append(link(k,t,p.k===k?'on':''));
  }
  if(p.n>=245&&p.n<=276){
    for(const [k,t] of [['mslip','留标志'],['mjudge','配卡'],['mteam','传信'],['mbox','选方案'],['mtest','练习'],['manswer','解答'],['moverlap','叠表']])
      nav.append(link(k,t,p.k===k?'on':''));
  }
  if(p.n>=277&&p.n<=319){
    for(const [k,t] of [['npress','响铃'],['nthree','分组'],['ndata','带数'],['nconstruct','备卡'],['nswap','换路'],['ntest','练习'],['nanswer','解答'],['nnext','备库题'],['nreply','备库解答']])
      nav.append(link(k,t,p.k===k?'on':''));
  }
  const hits=all('.side-link');
  hits.forEach(a=>{
    const current=p.a!=='answer'&&p.l&&Number(a.dataset.chapter)===p.l||a.hash==='#'+p.k;
    a.classList.toggle('on',!!current);
    if(current)a.setAttribute('aria-current','true');else a.removeAttribute('aria-current');
  });
}
function bottom(p){
  const node=el('turn');node.replaceChildren();
  for(const i of [-1,1]){
    const o=pages[p.n-1+i];if(!o){node.append(document.createElement('span'));continue}
    const a=link(o.k,label(o));const hint=document.createElement('small');
    hint.textContent=i===-1?'← 上一页　'+o.n:'下一页　'+o.n+' →';a.prepend(hint);node.append(a);
  }
}
function go(hash,focus){
  const name=(hash||'').replace(/^#/,''),dest=el(name),lab=dest&&dest.matches('.lab,.quick,.bench')?dest:null;
  const p=meta.get(lab?lab.closest('.leaf').id:name)||pages[0];
  const current=el(p.k);
  if(small.matches)menu(false);
  if(p!==here){
    if(here)el(here.k).hidden=true;else leaves.forEach(n=>n.hidden=n!==current);
    current.hidden=false;here=p;
    if(p.k!=='cover'){lastRead=p;keep('page',p.k)}else showContinue();
    document.title=(p.n===1?'分析事件结构 · 互动读本':label(p)+' · 分析事件结构');
    el('progress').style.width=(p.n/pages.length*100)+'%';
    chapterNav(p);bottom(p);bookmarks();
  }
  const room=current.querySelector('.lab');
  if(room&&!room.dataset.ready){startLab(room);room.dataset.ready='yes'}
  part=lab||current;
  if(focus){const target=part.querySelector(lab?'h3':'h1');if(target){target.tabIndex=-1;target.focus({preventScroll:true})}}
  if(lab)lab.scrollIntoView({block:'start'});else window.scrollTo(0,0);
}
function jump(hash){
  if(location.hash===hash)go(hash,true);else location.hash=hash;
}
document.addEventListener('click',e=>{
  const a=e.target.closest('a');
  if(a&&a.getAttribute('href').startsWith('#')&&!e.metaKey&&!e.ctrlKey&&!e.shiftKey&&!e.altKey){
    e.preventDefault();
    const hash=a.dataset.labjump?'#lab'+here.l:a.dataset.checkjump?'#check'+here.l:a.hash;
    if(a.closest('#hits')){el('query').value='';search()}
    jump(hash);return;
  }
  const pic=e.target.closest('.diagram');
  if(pic){
    el('largeart').replaceChildren(pic.querySelector('svg').cloneNode(true));
    el('description').textContent=pic.getAttribute('aria-label').replace('放大图，','');
    el('zoom').showModal();el('largeart').scrollLeft=0;
  }
});
el('zoom').addEventListener('click',e=>{if(e.target===el('zoom'))el('zoom').close()});
const checks=all('[data-check]');
const record=new Map(checks.map(q=>{
  const n=q.dataset.check,v=get('check/'+n,'');
  return [n,['review','pass'].includes(v)?v:''];
}));
function track(){
  const wrap=el('learning'),open=!!wrap.querySelector('details[open]');
  wrap.replaceChildren();
  const det=document.createElement('details');det.className='study';det.open=open;
  const summary=document.createElement('summary');
  const done=Array.from(record.values()).filter(x=>x==='pass').length;
  const retry=Array.from(record.values()).filter(x=>x==='review').length;
  summary.textContent='当堂自测　'+done+'/24 已答对'+(retry?'　'+retry+' 待练':'');det.append(summary);
  const hint=document.createElement('p');hint.textContent='点课号练习。✓ 表示最近答对，↻ 表示可以再试。记录只在本机当前浏览器使用。';det.append(hint);
  const grid=document.createElement('div');grid.className='checkgrid';
  for(const q of checks){
    const n=q.dataset.check,s=record.get(n);
    const a=link(q.id,(s==='pass'?'✓ ':s==='review'?'↻ ':'')+n,s||'');
    const lesson=pages.find(p=>p.a==='open'&&p.l===Number(n));
    a.title=lesson.t;a.setAttribute('aria-label',label(lesson)+(s==='pass'?' 已答对':s==='review'?' 待练':' 未答'));grid.append(a);
  }
  det.append(grid);wrap.append(det);
}
for(const q of checks){
  const n=q.dataset.check,opts=Array.from(q.querySelectorAll('[data-right]')),msg=q.querySelector('.explanation'),recap=q.querySelector('.recap');
  const actions=document.createElement('div');actions.className='recap';actions.hidden=true;
  const again=link('ex'+n.padStart(2,'0'),'去做本课三道练习');actions.append(again);
  const next=Number(n)+1;
  const follow=link(next===25?'exam':'p'+String(next).padStart(2,'0'),next===25?'去做结业挑战 →':'读第 '+next+' 课 →');
  actions.append(follow);q.append(actions);
  function clear(){
    opts.forEach(x=>{x.classList.remove('guess','correct');x.setAttribute('aria-pressed','false')});
    msg.textContent='';msg.className='explanation';actions.hidden=true;recap.hidden=true;
  }
  function status(s){
    record.set(n,s);if(!keep('check/'+n,s))say('本次无法保存进度，仍可在打开期间自测。');
    track();
  }
  clear();q.querySelector('.redo').onclick=()=>{clear();status('');opts[0].focus({preventScroll:true})};
  opts.forEach(b=>b.onclick=()=>{
    clear();
    const ok=b.dataset.right==='1';b.classList.add(ok?'correct':'guess');b.setAttribute('aria-pressed','true');
    msg.className='explanation feedback'+(ok?'':' attention');
    msg.textContent=(ok?'答对了。':'再想一步。')+b.dataset.explain;recap.hidden=ok;actions.hidden=!ok;
    status(ok?'pass':'review');
    const r=msg.getBoundingClientRect();if(r.bottom>innerHeight-10)msg.scrollIntoView({block:'nearest'});
  });
}
track();
const notes=all('textarea[data-q]');
function storageMsg(t){
  const n=t.closest('.leaf').querySelector('p.small');if(n&&!canSave)n.textContent='本次浏览无法使用本地保存。离开前请导出作答。';
}
for(const t of notes){
  const k='work/'+t.dataset.q,v=get(k,'');t.value=typeof v==='string'?v:'';storageMsg(t);
  t.addEventListener('input',()=>{keep(k,t.value);storageMsg(t)});
}
function exportNotes(){
  const done=notes.filter(t=>t.value.trim());
  if(!done.length){say('还没写下作答。先到每一课的练习页试试。');return}
  const txt=['《分析事件结构》　我的练习','已填写 '+done.length+' / '+notes.length+' 题',''];
  done.forEach(t=>{
    const p=meta.get(t.closest('.leaf').id),ask=t.closest('.problem').querySelector('.asked div');
    txt.push('第 '+p.l+' 课　'+p.t+'　/　课本第 '+p.n+' 页　/　第 '+t.dataset.q.split('-')[1]+' 题',ask.textContent,t.value,'');
  });
  const u=URL.createObjectURL(new Blob(['\ufeff'+txt.join('\r\n')],{type:'text/plain;charset=utf-8'}));
  const a=document.createElement('a');a.href=u;a.download='分析事件结构·我的练习.txt';a.hidden=true;document.body.append(a);a.click();a.remove();
  setTimeout(()=>URL.revokeObjectURL(u),5000);say('已准备好 '+done.length+' 道作答，请查看浏览器的下载记录。');
}
all('[data-export]').forEach(elm=>elm.onclick=exportNotes);
window.addEventListener('hashchange',()=>go(location.hash,true));
window.addEventListener('keydown',e=>{
  if(e.defaultPrevented||e.altKey||e.ctrlKey||e.metaKey||e.shiftKey||el('zoom').open||e.isComposing)return;
  if(e.key==='Escape'&&small.matches&&document.body.classList.contains('navigating')){menu(false);el('menu').focus();return}
  if(e.target.closest('input,textarea,select,button,summary,[contenteditable]')||document.body.classList.contains('navigating'))return;
  const a=e.key==='ArrowLeft'?-1:e.key==='ArrowRight'?1:0;
  if(a&&pages[here.n-1+a]){e.preventDefault();jump('#'+pages[here.n-1+a].k)}
});
go(location.hash,false);
})();
