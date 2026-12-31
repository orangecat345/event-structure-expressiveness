/* 每课一张动手台。所有输入都取自本页的按钮和有界滑块。 */
function startLab(room){
  'use strict';
  const n=Number(room.dataset.lab),box=room.querySelector('.bodylab');
  const reset=room.querySelector('[data-reset]');
  reset.onclick=()=>{startLab(room);reset.focus({preventScroll:true})};
  box.replaceChildren();
  const dest=document.createElement('div');
  dest.className='report';dest.setAttribute('aria-live','polite');dest.setAttribute('aria-atomic','true');
  let draw=()=>{};
  const show=()=>draw();
  function node(tag,cl,text,parent=box){const m=document.createElement(tag);if(cl)m.className=cl;if(text!==undefined)m.textContent=text;parent.append(m);return m}
  function p(t){node('p','',t)}
  function sub(t){node('div','cap',t)}
  function note(t){node('div','labnote',t)}
  function btn(t,f,parent,aria){const b=node('button','item',t,parent);b.type='button';b.onclick=f;if(aria)b.setAttribute('aria-label',aria);return b}
  function set(b,v){b.classList.toggle('chosen',Boolean(v));b.setAttribute('aria-pressed',String(Boolean(v)))}
  function row(items,f){
    const r=node('div','tools');return items.map((t,i)=>btn(t,()=>{f(i,t);show()},r));
  }
  function choices(items,initial=0){
    let sel=initial;
    const bs=row(items,i=>{sel=i;paint()});
    function paint(){bs.forEach((b,i)=>set(b,i===sel))}paint();return ()=>sel;
  }
  function slider(label,lo,hi,value,units='',step=1){
    const l=node('label');node('span','',label,l);
    const a=node('input','',undefined,l);a.type='range';a.min=lo;a.max=hi;a.step=step;a.value=value;a.setAttribute('aria-label',label);
    const out=node('output','',a.value+units,l);
    a.oninput=()=>{out.textContent=a.value+units;show()};return ()=>Number(a.value);
  }
  function table(rows){
    return '<div class="scroll"><table>'+rows.map((xs,i)=>'<tr>'+xs.map(x=>i?'<td>'+x+'</td>':'<th>'+x+'</th>').join('')+'</tr>').join('')+'</table></div>';
  }
  function feedback(text,warning=false){return '<div class="feedback'+(warning?' attention':'')+'">'+text+'</div>'}
  const trace=t=>'<div class="trace">'+t+'</div>', hint=t=>'<p class="explain">'+t+'</p>';
  function render(f){draw=()=>{dest.innerHTML=f()};box.append(dest);draw()}
  const list=w=>Array.from(w).join('、')||'空白', good=x=>x?'能':'不能', bit=x=>x?1:0;
  const asWord=h=>h||'空白';
  const paths=['b','dac','cab','cba'];
  function walk(w,q,step){let trail=[q];let prefix='';for(const x of w){q=step(q,x,prefix);prefix+=x;trail.push(q)}return trail}
  function steps(on){
    let history='',why='';
    const r=row(['a','b','c','d','退一步'],(i,k)=>{
      why='';
      if(i===4){history=history.slice(0,-1);return}
      if(paths.some(w=>w.startsWith(history+k)))history+=k;
      else why=asWord(history)+' 后不能按 '+k+'。原来的码保持不变。';
    });
    const next=()=>['a','b','c','d'].filter(k=>paths.some(w=>w.startsWith(history+k))).join('、')||'没有，已经到终点';
    render(()=>{r[4].disabled=!history;return trace('走过　'+asWord(history)+'<br>可按　'+next())+(why?feedback(why,true):'')+on(history)});
  }
  if(n===1){
    p('先试 C。再把三张卡都推到右边，按“另走一遍”，换个次序发水。最后遮住经过，请旁观者判断谁先。');
    let seq='',msg='',old='',warn=false,hidden=false,stars=false,first='',prior='';
    const buttons=row(['A　验券','B　备杯','C　发水'],i=>{
      const k='ABC'[i];warn=true;
      if(seq.includes(k)){msg='这张卡已经在右边了。每张卡只能推一次。';return}
      if(k==='C'&&seq.length<2){msg='先等一等。还缺 '+['A 验券','B 备杯'].filter((_,j)=>!seq.includes('AB'[j])).join(' 和 ')+'。发水卡留在原地。';return}
      if(stars&&!seq)first=k;
      seq+=k;warn=false;
      msg=seq.length===1?'现在右边只有一张。还差哪张卡才能发水？':seq.length===2?'两张前提都齐了。记住这张照片，再试试发水。':old&&old!==seq?'你走出了两种经过。按“遮住经过”，只看右边的卡，还认得出谁先吗？':'发完了。记下第一步是谁，换一种次序再来一轮。';
    });
    function restart(){
      if(seq.length===3){old=seq;prior=first}
      seq='';msg='';first='';warn=false;
    }
    const again=row(['另走一遍','退一步'],i=>{
      if(!i){restart();return}
      seq=seq.slice(0,-1);if(!seq)first='';msg='';warn=false;
    });
    const mode=row(['遮住经过','留星重走'],i=>{
      if(!i){hidden=!hidden;msg='';warn=false;return}
      restart();stars=!stars;
      msg=stars?'这一轮从头开始。第一张办完时，给它留一颗星。':'这一轮从头开始。不给第一张卡做记号。';
    });
    render(()=>{
      buttons.forEach((b,i)=>set(b,seq.includes('ABC'[i])));again[1].disabled=!seq||hidden;
      mode[0].textContent=hidden?'揭开经过':'遮住经过';mode[1].textContent=stars?'去星重走':'留星重走';
      const cards=Array.from('ABC');
      const star=x=>x?'★ '+x:'没留星';
      const snap=h=>cards.filter(x=>h.includes(x)).join(' ')||'空白';
      const label=(h,f)=>hidden?snap(h)+'　'+star(f):asWord(h)+(f?'　'+star(f):'');
      const line=hidden?'只看已办区，能知道谁先吗？':'按“另走一遍”，试试另一种开头。';
      const prompt=hidden&&seq.length===3?(first?'星在第一张卡办完时就留下了。用“另走一遍”换个顺序，星还会落在同一张卡上吗？':'没有星，右边永远按 A、B、C 排好。按“留星重走”，给先办完的人留下一个记号。'):line;
      const half=(label,done)=>'<div class="halfdesk"><b>'+label+'</b><div class="cardstack">'+(cards.filter(x=>seq.includes(x)===done).map(x=>'<span class="chip c'+x+'"><b>'+x+'</b>'+({A:'验券',B:'备杯',C:'发水'})[x]+'</span>').join('')||'<span class="emptydesk">空白</span>')+'</div></div>';
      return '<div class="littledesk">'+half('左边　待办',false)+half('右边　办完',true)+'</div>'+
        trace('这一轮　'+label(seq,first)+(old?'<br>上一轮　'+label(old,prior):''))+feedback(warn?msg:(hidden?prompt:msg||'只拿一张试试。点过的卡会变色。'),warn);
    });
  }else if(n===2){
    p('想拍哪几张卡，就把它们按亮。再按一次可以撤掉。先试 A、C、D 同框。');
    let x=new Set();const done=new Set();
    const bs=row(['A','B','C','D','E'],(_,k)=>x.has(k)?x.delete(k):x.add(k));
    const has=k=>x.has(k);
    render(()=>{
      bs.forEach(b=>set(b,has(b.textContent)));
      const picked=Array.from(x).sort().join(''),errors=[];
      if(has('B')&&!has('A'))errors.push('选猫之前还要领券 A。');
      if(has('C')&&!has('A'))errors.push('选鸟之前还要领券 A。');
      if(has('D')&&!has('B'))errors.push('给猫涂色 D 缺少猫贴纸 B。');
      if(has('C')&&has('B'))errors.push('同一张券不能同时选猫和鸟。');
      if(has('C')&&has('D'))errors.push('选了鸟就不能给猫涂色，补上 B 也没用。');
      if(!errors.length)done.add(picked);
      return trace('照片　{ '+Array.from(picked).join(', ')+' }')+feedback(errors.join(' ')||(picked?'能摆出来。试按 '+picked+' 的次序推卡。':'空桌也是一张合规照片。'),!!errors.length)+
        hint('你已经找到了 '+done.size+' 张不同的合规照片。'+(done.size===10?'全找齐了。哪五张恰好没有 E？':'只改变 E，前面那几条判断会变吗？'));
    });
  }else if(n===3){
    p('把同一段话接在 AB 和 BA 后。先试 C，再加一个字母。找一段让两边答案不一样的后续。');
    const task=choices(['分清 X 和 Y','只记“有人发言”']);
    const suffix=choices(['空白','C','CX','CY','X','Y'],1);
    render(()=>{
      const s=['','C','CX','CY','X','Y'][suffix()];
      const project=w=>task()?w.replace(/[XY]/g,'发言'):w;
      const r=['AB','BA'].map((h,i)=>[h,project(s)||'空白',good(project(['CX','CY'][i]).startsWith(project(s)))]);
      const diff=r[0][2]!==r[1][2];
      return table([['原来的路','接上','能走完吗'],...r])+feedback(diff?'这段后续把两条路分开了。指出第一个不同的答案，再试试隐藏姓名。':task()?'两人都只说“发言”。这项观察已经看不见发言人了。':s==='C'?'两边都能核对名单。试着再加 X 或 Y。':'这一次还没有分开。两边都不能，也是相同的答案。');
    });
  }else if(n===4){
    p('每盏灯只按一次，谁先都行。把灯加到四盏，再加到十盏。哪一列长得更快？');
    const count=slider('灯的数量',1,12,3,' 盏');
    render(()=>{
      const a=count();let fact=1;for(let i=2;i<=a;i++)fact*=i;
      const prod=Array.from({length:a},(_,i)=>a-i).join(' × ');
      return table([['灯数','按完的顺序','所有阶段的照片'],[a,fact.toLocaleString('zh-CN'),(2**a).toLocaleString('zh-CN')]])+
        feedback('第一列算法　'+prod+' = '+fact.toLocaleString('zh-CN')+'。<br>照片算法　每盏灯都有亮、灭两种可能，把 '+a+' 个 2 相乘。')+
        hint('一列只数按到底的路，另一列连中途的照片也数。灯少时，第二列的数可能更大。');
    });
  }else if(n===5){
    p('先按 B 再按 A，接着核对。切换一条规则，看看同一段经过会叫谁发言。');
    const rule=choices(['A 只在 B 未到时翻正','A 来就翻正']);
    let h='',err='';
    row(['A 报到','B 报到','C 核对','退一步'],i=>{
      err='';if(i===3){h=h.slice(0,-1);return}
      const k='ABC'[i];if(h.includes(k))err='这轮已经办过 '+k+'。';
      else if(i===2&&h.length<2)err='人还没到齐，先完成两次报到。';
      else h+=k;
    });
    render(()=>{
      const f=bit(rule()?h.includes('A'):h.startsWith('A')),b=bit(h.includes('B')),who=f?'A':'B',wrong=who!==h[0];
      return trace('记录　'+asWord(h)+'　　b = '+b+'　　f = '+f)+(err?feedback(err,true):'')+
       (h.endsWith('C')?feedback('报到时 '+h[0]+' 先到。机器叫 '+who+' 发言。'+(wrong?'这次叫错了。回到 A 报到前看一眼 b。':'这次答对了。两种到达次序都查过了吗？'),wrong):
        feedback('硬币'+(f?'正':'反')+'面朝上。还没核对名单，谁都不能发言。'))+hint('切换规则时，机器会从空桌重新演一遍上面的记录。');
    });
  }else if(n===6){
    p('选一台机器和一个问题。试着让机器只凭窗口里的东西回答，结果相同的两行能不能共用一句话？');
    const see=choices(['只看人数','能看名单','还知道顺序']);
    const ask=choices(['人到齐了吗','A 来了吗','齐了以后谁先到'],2);
    render(()=>{
      const arr=ask()===2?['AB','BA']:['','A','B','AB','BA'];
      const r=arr.map(w=>[asWord(w),[w.length+' 人',Array.from(w).sort().join('、')||'无人',asWord(w)][see()],[w.length===2?'齐了':'没齐',w.includes('A')?'来了':'没来',w[0]||''][ask()]]);
      let clash='';
      for(let i=0;i<r.length&&!clash;i++)for(let j=i+1;j<r.length&&!clash;j++)if(r[i][1]===r[j][1]&&r[i][2]!==r[j][2])clash=r[i][0]+' 和 '+r[j][0];
      return table([['历史','窗口里','应答'],...r])+feedback(clash?'难住它了。'+clash+' 看到的一样，答案却不同。应加哪扇窗？':'能做。把窗口里相同的行合起来，每组都只有一个答案。看看能否再少看一点。',!!clash);
    });
  }else if(n===7){
    p('接力赛的总时间定为 60 秒。选三道考题，或者只留一道。看一看，要分开多少种第一段用时。');
    const kind=choices(['恰好 60 秒','不超过 60 秒']);
    const test=choices(['三种都考','只考 50 秒','只考 40 秒','只考 30 秒']);
    render(()=>{
      const ys=test()?[60-test()*10]:[50,40,30];
      const rows=[10,20,30].map(x=>ys.map(y=>bit(kind()?x+y<=60:x+y===60)));
      const names=[...new Set(rows.map(s=>s.join('')))];
      return table([['第一段',...ys.map(y=>y+' 秒'),'纸条'],...rows.map((r,i)=>[(i+1)*10+' 秒',...r,'甲乙丙'[names.indexOf(r.join(''))]])])+
        feedback('最少 '+names.length+' 种纸条。逐行看 0 和 1。两行只要有一格不同，就不能写成同一种。')+hint('这里的纸条只要回答表头列出的题目。增加考题以后要重新分组。');
    });
  }else if(n===8){
    p('来一百人。甲机对 AB 有八成中奖机会，对 BA 只有两成。乙机两组都是五成。把 AB 人数移到一半，再移走。');
    const amount=slider('走 AB 的人数',0,100,50,' 人',10);
    render(()=>{
      const a=amount(),b=100-a,t=0.8*a+0.2*b;
      return table([['组别','人数','甲机平均中奖人数','乙机平均中奖人数'],['AB',a,8*a/10,a/2],['BA',b,2*b/10,b/2],['合计',100,Math.round(t),50]])+
        feedback(a===50?'合计都是 50。单独挑出 AB 的 50 人再比一次，有几个人的差距？':'走 AB 的人越多，甲机的平均中奖人数越大。两台现在平均相差 '+Math.round(Math.abs(t-50))+' 人。')+hint('表里算的是固定分组后反复试验的平均数。一次抽签可能偏高，也可能偏低。');
    });
  }else if(n===9){
    p('换牌人能看全桌，助手挡住已发水的查询。你替发水员开窗。试试只开一扇，再开两扇。');
    let a=false,b=false;
    const bs=row(['开 A 窗','开 B 窗'],i=>i?b=!b:a=!a);
    render(()=>{
      set(bs[0],a);set(bs[1],b);
      const rows=['','A','B','AB'].map(w=>{
        const x=bit(w.includes('A')),y=bit(w.includes('B'));
        return [asWord(w),[(a?'A='+x:''),(b?'B='+y:'')].filter(Boolean).join('，')||'无',a&&b?'空白':a?y:b?x:x*y,good(x*y)];
      });
      return table([['照片','窗口','另挂牌','能发水'],...rows])+feedback(a&&b?'只用一个空白码。两扇窗足以判断，用到的额外记忆是零位。':'至少两个码。比较 '+(a?'A':b?'B':'空白')+' 和 AB，窗口给的消息一样。表中写法正好用两个码。');
    });
  }else if(n===10){
    p('点一下座位就换一种标记。相邻座位不能相同，别漏了 5 和 1。轮流试试只用两色和准用三色。');
    const colors=['●','▲','■'];let marks=[0,1,0,1,0],allow=2;
    const opt=row(['只用两色','准用三色'],i=>{allow=i+2;marks=marks.map(x=>x%allow)});
    const bs=row(['1','2','3','4','5'],i=>marks[i]=(marks[i]+1)%allow);
    render(()=>{
      opt.forEach((x,i)=>set(x,i+2===allow));
      const bad=[];
      bs.forEach((b,i)=>{
        b.textContent=(i+1)+'　'+colors[marks[i]];b.style.color=['#006761','#22578B','#974219'][marks[i]];
        if(marks[i]===marks[(i+1)%5])bad.push((i+1)+' 和 '+((i+1)%5+1));
      });
      return trace('环上走一圈　'+marks.concat(marks[0]).map(x=>colors[x]).join(' → '))+feedback(bad.length?'撞色了。检查 '+bad.join('、')+'。'+(allow===2?'顺着环交替涂，冲突会跑到哪里？':'试试给冲突的一端换第三种标记。'):'五对全不撞色。第三种标记把最后一个缺口补上了。',bad.length>0);
    });
  }else if(n===11){
    p('把两条交换过的路放在一起。从左到右查旧码。试着让终点合起来，再看看你为此改了什么。');
    const mode=choices(['两码，盲换','两码，b 能看 a','三码，盲换']);
    const step=slider('两条路走到第几步',0,3,3,' 步');
    render(()=>{
      const update=(q,k,w)=>k==='a'?(mode()===2&&q===2?1:0):k==='b'?(mode()===2&&q===1?2:(mode()===1&&w.includes('a')?0:1)):1;
      const pos=step(),rows=['cab','cba'].map(w=>{
        const codes=walk(w,0,update);return [w,...codes.map((x,i)=>i===0?'0':i>pos?'…':w[i-1]+' → '+x)];
      });
      return table([['路','起点','第 1 步','第 2 步','第 3 步'],...rows])+
        feedback(pos===3?['终点分别为 1、0。只用两码还要盲换，最后一次更新把顺序留了下来。W = 2。','终点都为 0。b 看一眼 a，就分得清空白与 ca。仍只用两码，W = 1。','终点都为 1。多出的 2 让 cb 得到了自己的码，接下来按 a 就能回到 1。W = 1。'][mode()]:'先猜下一格。把滑块向右挪一格，核对刚才的更新。')+
        hint('先检查能否正确回答所有许可，再谈省码。用课本的完整表核对 b、d 和 da 处的决定。');
    });
    tryCoding(box);
  }else if(n===12){
    p('每桌都只许盲换。同一交换类内，你希望结局越少越好。把预算调到 16、17、18，比一比哪一步真正帮了忙。');
    const amount=slider('总预算 K',1,32,16,' 码');
    render(()=>{
      const k=amount(),level=[27,18,12,8].find(x=>k>=x);
      if(!level)return feedback('连许可要求也做不到。三桌已有八个必须分开的局面。',true);
      const [w,plan]=({8:[8,'2 × 2 × 2'],12:[4,'3 × 2 × 2'],18:[2,'3 × 3 × 2'],27:[1,'3 × 3 × 3']})[level];
      return trace('最小 W = '+w+'　　可用 '+plan+' = '+level+' 码')+
        feedback('预算还余 '+(k-level)+' 码。'+(w===1?'交换过的两种次序都能合起来了。':'至少再加 '+([12,18,27].find(x=>x>k)-k)+' 码，才能到下一档。'))+
        hint('这是课本三份 X 的已证结果表。右边的拼法只给出上界。若多开读窗，须换一张表。');
    });
  }

  else if(n===13){
    p('一轮开始时，先决定用广播机还是独立机。把广播机会调到一半。再调高一点，看看哪一项一直没变。');
    const mix=slider('用广播机的机会',0,100,50,'%',5);
    render(()=>{
      const gpu=mix(),ind=100-gpu,win=ind/4+gpu;
      return table([['我们查什么','这台混合机'],['甲站记为 00 的机会','25%'],['三站时间都为早','12.5%'],['三盏灯都亮','12.5%'],['三站圈中数相同',win+'%'],['可能的完整记录',ind?'64 种':'16 种']])+
        feedback('独立机贡献 '+ind+'% × 1/4，广播机贡献 '+gpu+'% × 1。合起来是 '+win+'%。'+(gpu===50?'这就是 5/8。':''))+
        hint(ind?'还给独立机留了机会，所以每一种完整记录都可能出现。':'只有广播机了。一个广播数配上三站的八种时间，共 2 × 8 种。');
    });
  }else if(n===14){
    p('先选一张牌。深色格都允许用它，格内数字是按“能用的最小编号”写下的牌。点任意一格检查它还有谁能管。');
    const permits=['13/13','13/24','24/13','24/24','35/35','35/41','41/35','52/52'].map(t=>t.split('/'));
    const pick=choices(['1','2','3','4','5','6','7','8'],1);
    let selected=[5,5];const grid=node('div','matrix');grid.style.gridTemplateColumns='repeat(6,1fr)';
    const can=(r,c)=>permits.flatMap(([a,b],i)=>(a.includes(r)&&b.includes(c))?[i+1]:[]);
    const cells=[];
    for(let r=0;r<6;r++)for(let c=0;c<6;c++){
      if(!r||!c){node('span','peek slot',r?'行'+r:c?'列'+c:'',grid);continue}
      const a=can(r,c),b=btn(a[0],()=>{selected=[r,c];show()},grid,'第 '+r+' 行第 '+c+' 列，写 '+a[0]+' 号牌');
      b.classList.add('slot');cells.push({b,r,c,a});
    }
    render(()=>{
      const k=pick(),[rows,cols]=permits[k],[r,c]=selected,a=can(r,c);
      for(const slot of cells){
        slot.b.classList.toggle('em',slot.a.includes(k+1));
        slot.b.classList.toggle('edge',slot.r===r&&slot.c===c);
        slot.b.setAttribute('aria-pressed',String(slot.r===r&&slot.c===c));
      }
      return feedback((k+1)+' 号牌可去第 '+list(rows)+' 行和第 '+list(cols)+' 列交出的四格。')+
        hint('虚线框里的 ('+r+', '+c+') 可以用 '+a.join('、')+' 号牌。按约定写 '+a[0]+'。');
    });
  }else if(n===15){
    p('一张换码表，从 0 和从 1 同时试。先走 cab，再退两步试另外一条路。每一步都比较同一列。');
    const f={a:[0,0,0,4,2],b:[2,3,4,2,0],c:[2,3,3,3,3],d:[2,3,3,3,3]};
    const run=(w,q)=>walk(w,q,(v,k)=>f[k][v]);
    steps(w=>{
      const a=run(w,0),b=run(w,1);
      const terminal=['cab','cba'].includes(w);
      return table([['起点',...Array.from(w)],a,b])+
        feedback(terminal?'走 cab 或 cba，从 0 出发都到 2，从 1 出发都到 0。交换次序可以忘掉，起点的区别还在。':'现在两行的末尾是 '+a.at(-1)+' 和 '+b.at(-1)+'。同一条路，起点仍可分清。')+
        hint('这里只能走 X 允许的路。表中有数，不等于可以任意按。');
    });
  }else if(n===16){
    p('只能给某一处分叉调换低、高的名字。试着把四格都变成 0。先试左表，再试右表。');
    let v=[0,1,1,0],moves=[];
    const vals=[[0,1,1,0],[0,0,0,1]];
    const switcher=row(['从左表开始','从右表开始'],i=>{v=vals[i].slice();moves=[]});
    const bs=row(['翻 L1 行','翻 L2 行','翻 R1 列','翻 R2 列'],(i,k)=>{
      for(const j of [[0,1],[2,3],[0,2],[1,3]][i])v[j]^=1;moves.push(k);
    });
    render(()=>{
      const odd=v.reduce((t,x)=>t+x,0)%2;switcher.forEach((b,i)=>set(b,i===odd));
      const count=v.filter(Boolean).length;
      return table([['','R1','R2'],['L1',v[0],v[1]],['L2',v[2],v[3]]])+hint('最近的操作　'+(moves.slice(-5).join('，')||'还没翻过'))+
       feedback('现在有 '+count+' 个 1，是'+(odd?'奇数。每次改名只动两个角，奇偶能变吗？':count?'偶数。先把第一行清空，再看第二行。':'偶数。你做到了。请说出哪一次只改了名字，没有改机器。'));
    });
  }else if(n===17){
    p('a 添一条“提交前要补证明”的要求，d 擦掉它。先走 ad，试提交，再换成 da。');
    let w='',why='';
    row(['a 加要求','d 撤要求','c 补证明','t 提交','退一步'],i=>{
      why='';if(i===4){w=w.slice(0,-1);return}
      const k='adct'[i];if(w.endsWith('t'))why='已经提交，本次实验到此结束。';
      else if(w.includes(k))why='每张卡最多一次。';
      else if(k==='t'&&!allowed())why='还缺 c。此刻提交不会成功。';
      else w+=k;
    });
    const need=()=>w.lastIndexOf('a')>w.lastIndexOf('d'),allowed=()=>!need()||w.includes('c');
    render(()=>trace('经过　'+asWord(w)+'<br>照片　{ '+Array.from(w).sort().join(', ')+' }<br>现有要求　'+(need()?'c → t':'无'))+
      feedback(why||(w.endsWith('t')?'提交成功。':(allowed()?'现在可以提交。':'现在还不能提交。')+'此时若只给你照片，能确定先前哪根箭头被擦过吗？'),!!why));
  }else if(n===18){
    p('试写一条总记录。每添一个字母，两个人只抄自己管的名字。请故意漏一个人就发水。');
    let h='';const bs=row(['A','B','C','退一步'],(i,k)=>{h=i===3?h.slice(0,-1):h+k});
    render(()=>{
      const left=h.replace(/B/g,''),right=h.replace(/A/g,''),a='AC'.startsWith(left),b='BC'.startsWith(right);
      bs.slice(0,3).forEach(x=>x.disabled=h.length>=8);bs[3].disabled=h.length===0;
      return trace('总记录　'+asWord(h))+table([['由谁查','只抄到','符合小册子吗'],['左边',asWord(left),a?'是':'否'],['右边',asWord(right),b?'是':'否']])+
        feedback(a&&b?'两边都接受。合法记录可以停在半途。C 在总记录里只算一次。':'被'+(!a&&!b?'左右两边':!a?'左边':'右边')+'查出。退到第一次出错之前，检查下一张卡。',!(a&&b))+hint('这里每次试写至多八个字母，足够检查误发和重复发。');
    });
  }else if(n===19||n===20){
    const phase=n===20;
    p(phase?'按 T、F、B、T、F，观察每一步只翻动哪一位。退回第二步，把中间的 B、T 调换，再比较。':'先登记 37，再采样。趁下游还没有归还，先登记 52。试试此时能不能采样。');
    let history='',err='';
    function play(){
      let t=0,f=0,b=0,waiting='',out='',saved=[];
      const data=['37','52'];
      for(const op of history){
        if(op==='T'){waiting=data[t%2];t++}
        if(op==='F'){out=waiting;waiting='';f++}
        if(op==='B'){saved.push(out);out='';b++}
      }
      return {p:t%2,q:f%2,r:b%2,waiting,out,saved,next:data[t%2]};
    }
    const bs=row(['T 登记','F 采样','B 归还','退一步'],i=>{
      err='';if(i===3){history=history.slice(0,-1);return}
      const s=play();
      if(i===0&&s.waiting)err='上游正替你保管 '+s.waiting+'，暂时不能再登记。';
      else if(i===1&&s.out)err='盒里还有 '+s.out+'，先等下游归还。';
      else if(i===1&&!s.waiting)err='没有已登记的字可采。';
      else if(i===2&&!s.out)err='盒子是空的，没有旧字可归还。';
      else history+='TFB'[i];
    });
    render(()=>{
      const s=play(),w=s.p^s.q,o=s.q^s.r,st=['E 空','O 有旧字','W 等着','D 两件都在'][2*w+o];
      bs[0].textContent=phase?'T 翻 p':'T 登记 '+s.next;if(phase){bs[1].textContent='F 翻 q';bs[2].textContent='B 翻 r'}bs[3].disabled=!history;
      return trace('走过　'+asWord(history)+'<br>局面　'+st)+(phase?table([['p','q','r','w = p ⊕ q','o = q ⊕ r'],[s.p,s.q,s.r,w,o]]):'')+
       table([['上游代存','槽里的字','已经归还'],[s.waiting||'无',s.out||'无',s.saved.join('、')||'无']])+
       feedback(err||'下一步可以做 '+[!w?'T':'',w&&!o?'F':'',o?'B':''].filter(Boolean).join(' 或 ')+'。'+(w&&o?'先保住槽里这个字。':''),!!err)+
       hint(phase?'两枚相位牌不同，⊕ 的结果就是 1。相同就是 0。':'上游按 37、52 交替供数。数字由上游保持到采样时。');
    });
  }

  else if(n===21){
    p('I 带来 0，J 带来 1。先让 J 到，再试发布。等 I 也来后，连续按两次 F。');
    let h='',err='';
    const names=['空闲','只收 I','只收 J','已齐','已发布'],next=['IJ','J','I','F','B'];
    function state(){
      const word=h.split('B').pop(),i=bit(word.includes('I')),j=bit(word.includes('J'));
      return {i,j,v:i+2*j+bit(word.includes('F'))};
    }
    const buttons=row(['I 到达','J 到达','F 发布','B 归还','退一步'],i=>{
      err='';if(i===4){h=h.slice(0,-1);return}
      const x=state(),k='IJFB'[i];
      if(next[x.v].includes(k)){h+=k;return}
      if(x.v===4)err='这一轮已经发布过了。先等共同归还 B。';
      else if(k==='F')err='还少 '+(!x.i&&!x.j?'I 和 J':!x.i?'I':'J')+'。不能提前发。';
      else if(k==='B')err='还没向下游发布，不能归还。';
      else err='这一路本轮已经到过。';
    });
    render(()=>{
      const s=state();buttons[4].disabled=!h;
      return trace('走过　'+asWord(h)+'<br>局面　'+names[s.v]+'　　I、J 标志　'+s.i+s.j)+
        table([['下一步允许','发布次数','最近送出'],[list(next[s.v]),Array.from(h).filter(x=>x==='F').length,h.includes('F')?'0，取自 I':'尚未发布']])+
        feedback(err||['两路谁先到都行。','只差 J。它带来的值不发出去，到达却不可少。','等 I 到，才能知道要发的数字。','两位都是 1，下一步只准 F。','标志还是 11。刚才准许 F，现在只准 B。单靠这两位能分清吗？'][s.v],!!err);
    });
  }else if(n===22){
    p('从 00 出发，依次点 10、11、10。每次都让输出稳定。找一对相同输入，看看哪一列的结果变了。');
    const vals=['00','01','10','11'];let h=['00'];
    const bs=row(vals.concat(['退一步']),(i,k)=>{if(i===4){if(h.length>1)h.pop()}else h.push(k)});
    render(()=>{
      let z=0;const rec=h.map((x,i)=>{z=x==='00'?0:x==='11'?1:z;return [i,x,z,bit(x==='11')]});
      const same=rec.slice(0,-1).find(r=>r[1]===h.at(-1)&&r[2]!==z);
      bs[4].disabled=h.length===1;
      return table([['步','输入','C 元件','与门'],...rec.slice(-7)])+
        feedback(same?'第 '+same[0]+' 步和第 '+(h.length-1)+' 步输入都是 '+h.at(-1)+'，C 元件却答出 '+same[2]+' 和 '+z+'。它还记着上一次的一致意见。':h.at(-1)[0]===h.at(-1)[1]?'两边相同，C 元件写入 '+z+'。':'输入不同，C 元件保留旧答案 '+z+'。')+
        hint('只显示最近七步。这张台子试的是每一步都稳定后的逻辑规则。短脉冲能否被捕获还要另测。');
    });
  }else if(n===23){
    p('先只改间隔 s。试 2、3 和 8。再把两条延迟线一同缩短到 0。');
    const w=slider('每只脉冲宽 w',1,8,2,' ns'),d=slider('延迟 D',0,10,6,' ns'),s=slider('第二路晚到 s',0,18,3,' ns');
    render(()=>{
      const a=w(),b=d(),c=s(),end=b+c+a+1,parts=[],first=[Math.max(b,c),b+a],second=[b+c,b+c+a];
      for(const pair of [first,second]){
        if(pair[0]>=pair[1])continue;
        if(parts.length&&parts.at(-1)[1]>=pair[0])parts.at(-1)[1]=Math.max(parts.at(-1)[1],pair[1]);else parts.push(pair);
      }
      const bars=(label,intervals,second=false)=>'<div class="measure"><span>'+label+'</span><div class="meter '+(second?'orange':'')+'" aria-hidden="true">'+intervals.map(q=>'<i style="left:'+(100*q[0]/end)+'%;width:'+(100*(q[1]-q[0])/end)+'%"></i>').join('')+'</div></div>';
      const stamps=intervals=>intervals.map(q=>'['+q[0]+', '+q[1]+')').join(' 和 ');
      return hint('所有横条共用一把尺，左端 0，右端 '+end+' ns。')+bars('请求 I',[[0,a]])+bars('请求 J',[[c,c+a]])+bars('搬移通知',parts,true)+bars('严格式',[[c,c+a]])+
        feedback('搬移后有 '+parts.length+' 段通知　'+stamps(parts)+'。<br>严格式有 1 段　'+stamps([[c,c+a]])+'。',parts.length===2)+
        hint((parts.length===2?'两段确实分开。':c<=a?'两段重叠或刚好接上。':'开关打开时，第一段已经结束。')+'只有 '+a+' < s < '+(a+b)+' 时才会分成两段。'+(b===0?'现在这个区间为空。':'')+'此处假定标志立即写好且归还足够晚。');
    });
  }else if(n===24){
    p('只留两类历史测试都零失败的方案。再按你自己的要求筛选，剩下的按面积从小到大排。先把余量门槛从 40 降到 20。');
    const area=slider('核心面积上限',7,35,9,' μm²',.1),delay=slider('取数时间上限',400,1300,500,' ps',1),margin=slider('最小余量',0,180,40,' ps',1);
    const data=[['最小面积',7.308,470,13],['交叉项',7.434,453,28],['严格式加缓冲',8.064,470,44],['保留 6U 整形',20.412,995,22],['相位 C',33.516,1216,173]];
    render(()=>{
      let first='',total=0;
      const rows=data.map(([k,v,t,m])=>{
        const bad=[v>area()?'面积大':'',t>delay()?'取数慢':'',m<margin()?'余量少':''].filter(Boolean);
        if(!bad.length){if(!total)first=k;total++}
        return [k,v.toFixed(3),t,m,bad.join('、')||'通过'];
      });
      return table([['候选','面积','时间','余量','筛选'],...rows])+feedback(total?'共 '+total+' 行符合。在这张表里，面积最小的是“'+first+'”。':'没有一行同时满足。看看被排除的原因，试着只放宽一个要求。',!total)+
       hint('原件已有失败，先排除。这里只比较表里的已测结果。若还要求必须等到两枚标志都写好，请另查第 22 课的逻辑差别。');
    });
  }
}
