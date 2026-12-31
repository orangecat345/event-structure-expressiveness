/* 时差实验共读一份归档投影。图形只显示原始边沿，计算结果独立标明。 */
{
 const data=%%timegrid%%;
 const labels={'1':'通过一次','?':'未知态与时序告警','2':'确定重复',D:'采到旧值',M:'未收到通知'};
 const zm=['慢冷','慢热','快冷','快热'];
 const num=x=>String(x).replace(/-/g,'−');
 function dial(toolbar,title,min,max,start,update){
   const row=v('div','slide'),input=v('input'),text=v('b');
   input.type='range';input.min=min;input.max=max;input.step=1;input.value=start;
   input.setAttribute('aria-label',title);row.append(v('span','',title),input,text);toolbar.append(row);
   input.oninput=()=>{text.textContent=num(input.value)+' ps';update()};
   text.textContent=num(start)+' ps';
   return input;
 }
 function jump(button,box,input,values){
    for(const t of values)button(box,num(t),()=>{input.value=t;input.oninput()});
 }
 function spans(w){const a=[];for(let i=0;i<w.length;i+=2)a.push('['+num(w[i])+', '+num(w[i+1])+')');return a.join('、')}
 function chart(dest,rows){
    dest.replaceChildren();
    const times=rows.flatMap(k=>k[1]),min=Math.min(-20,...times)-20,max=Math.max(20,...times)+20;
    const pos=x=>100*(x-min)/(max-min);
    rows.forEach(([title,edges,code],i)=>{
       const h=v('div','signal'),track=v('div','track');h.append(v('b','',title),track);
       const zero=v('i','zero');zero.style.left=pos(0)+'%';track.append(zero);
       for(let j=0;j<edges.length;j+=2){
          const strip=v('i','pulse');strip.style.left=pos(edges[j])+'%';strip.style.width=pos(edges[j+1])-pos(edges[j])+'%';
          strip.style.background=code==='?'?'#957029':code==='2'?'#ad4523':i===0?'#336d96':'#19766c';track.append(strip);
       }
       dest.append(h,v('div','numeric',spans(edges)+(code?'　'+labels[code]:'')));
    });
 }
 panel('vtrack',({add,bar,button,line,result})=>{
    line('慢冷角，闭环原件。I 先到，给定数据 01。先选一个时差，猜它属于哪一类。');
    const step=bar(),q=dial(step,'I 早到',350,625,386,show);
    jump(button,bar(),q,[375,385,386,400,405,406,500,600]);
    const old=add(v('div','comparison'));
    const asks=bar(),plot=add(v('div','')),out=result();
    let guess='';
    const opts=[['1','通过'],['?','问号'],['2','重复']];
    for(const [k,name]of opts)button(asks,'我猜'+name,()=>{guess=k;draw()});
    button(asks,'直接揭开',()=>{guess='skip';draw()});
    function show(){guess='';draw()}
    function draw(){
      const t=Number(q.value),low=25*Math.floor(t/25),high=25*Math.ceil(t/25);
      const fetch=s=>data.samples[0][750+s];
      old.replaceChildren();
      for(const h of new Set([low,high])){
        const a=v('div','board');a.append(v('span','','旧刻度　'+h+' ps'),v('b','',labels[archive[data.corners[0]].raw[(h+4000)/25][10]]));old.append(a);
      }
      const r=fetch(t);
      out.dataset.label=guess?r[2]:'';
      if(!guess){plot.replaceChildren();out.classList.remove('warn');out.textContent=low===high?'旧表也量过这一格。试试把时差加 1。':'旧表没有这一格。两边的记录能保证中间的结果吗？';return}
      chart(plot,[['请求 I',[-t,292-t]],['请求 J',[0,292]],['通知',r[3],r[2]]]);
      const okay=guess===r[2];out.classList.toggle('warn',guess!=='skip'&&!okay);
      out.textContent=(guess==='skip'?'读到':okay?'猜对了':'再看记录')+'　'+labels[r[2]]+'。\n空白 '+(t-292)+' ps。'+(r[2]==='?'?'通知区间存在，未知态仍要保留。':'取走 '+r[4].length+' 次。')+'这格来自逐皮秒复验。';
    }
    show();
 });
 panel('vfour',({add,line,bar,result,button,choice})=>{
    line('同桌会保留一张最难排除的卡。你只要让剩下的卡全是通过，或全都没有通过。每一问后，可以再换一条线。');
    const deck=data.cards.map((r,i)=>['甲乙丙丁'[i],r[5],r[6],Number(r[7]==='1')]);
    let keep=deck.slice(),log=[];
    const strip=add(v('div','question-cards')),ctl=bar(),test=choice(ctl,'用这条线　',
      ['短脉宽至少 500','短脉宽至少 292','空白至少 295','空白至少 296','空白至少 9871'],0,()=>{});
    const checks=[[2,500],[2,292],[1,295],[1,296],[1,9871]];
    const ask=button(ctl,'提问',()=>{
      const [j,value]=checks[test.value],yes=keep.filter(x=>x[j]>=value),no=keep.filter(x=>x[j]<value);
      const previous=keep;
      keep=yes.some(x=>x[3])?yes:no;
      log.push({text:test.selectedOptions[0].text+'吗？　'+(keep===yes?'是':'否'),previous});show();
    });
    const undo=button(ctl,'撤回一问',()=>{if(log.length){keep=log.pop().previous;show()}});
    const out=result(),list=line('');
    function show(){
      strip.replaceChildren();
      deck.forEach(x=>{
        const el=v('section','cardrow');el.classList.toggle('faded',!keep.includes(x));
        el.append(v('b','',x[0]),v('span','','空白 '+x[1]),v('span','','短宽 '+x[2]),v('span','',keep.includes(x)?(x[3]?'通过':'未过'):'排除'));strip.append(el);
      });
      const done=new Set(keep.map(x=>x[3])).size===1;
      undo.disabled=!log.length;ask.disabled=done;test.disabled=done;
      out.textContent='已问 '+log.length+' 次　剩 '+keep.map(a=>a[0]).join('、')+'。'+(done?log.length===3?'三问正好。试试把第一问换掉。':'现在能答了。能不能少问一次？':'还不能确定是否通过。');
      list.textContent=log.map((x,j)=>(j+1)+'　'+x.text+(x.previous.length===(log[j+1]?.previous||keep).length?'　没有排除卡片':'')).join('\n');
    }
    show();
 });
 panel('vclock',({add,bar,line,result,button})=>{
    line('慢冷角的三张输入纸。拖开书签，只读这一刻已经发生的事。接收测试点的值另列出来，不给提前作答的人看。');
    const time=dial(bar(),'书签位置',595,790,601,show);
    jump(button,bar(),time,[600,601,603,604,778,782]);
    const ctrl=bar(),toggle=button(ctrl,'给出最终位',()=>{given=!given;show()});
    const list=add(v('div','clockboard')),out=result();let given=false;
    function show(){
      list.replaceChildren();const t=Number(time.value),codes=[];
      toggle.setAttribute('aria-pressed',String(given));toggle.textContent=given?'藏起最终位':'给出最终位';
      data.pair.forEach((r,i)=>{
        const changes=r.change.filter(x=>x[0]<=t),tests=r.capture.filter(x=>x[0]<=t);
        let a=v('div','board'),info=(changes.length?'I 在 '+changes[0][0]+' 变成 '+changes[0][1]:'I 一直为 '+r.start);
        if(given)info+='，最终 '+r.end;codes.push(info);
        a.append(v('b','','甲乙丙'[i]+'　'+info),v('span','',r.notify[0][0]<=t?'通知已亮':'通知未亮'),
           v('span','','测试点　'+(tests.length?tests[tests.length-1][1].toUpperCase():'尚无新变化')));
        list.append(a);
      });
      const n=new Set(codes).size;
      out.dataset.groups=n;
      out.textContent='按可见的输入可分 '+n+' 组。'+(n===3?'三张纸现在各自成一组。':codes[0]!==codes[1]?'甲已变，乙丙还分不开。':'甲乙还分不开。')+(t>=782?'\n仿真结束后判定　甲问号，乙采错，丙通过。':t>=601?'通知在 601 就开始了。':'还没到 601。');
      out.classList.toggle('warn',t>=601&&n<3);
    }
    show();
 });
 panel('vprice',({add,bar,line,button,choice,result})=>{
    const ctl=bar(),task=choice(ctl,'要回答　',['五类','过没过'],0,show),
      size=choice(ctl,'共用一个角　',Array.from({length:24},(_,i)=>(i+1)+' 路'),2,show);
    const h=dial(bar(),'提前',0,96,43,show);
    jump(button,bar(),h,[0,12,13,42,43,96]);
    const cards=add(v('div','clockboard')),out=result();
    line('一批只回一次。回 1 位时最多分两组，回 2 位时最多分四组。正向把整批合成一条定长消息。只算位数。');
    function show(){
      const n=Number(size.value)+1,t=Number(h.value),k=task.value==='0'?'fine':'binary',
        rule=data.turns[k].find(r=>r[0]<=t&&t<=r[1]);
      cards.replaceChildren();
      const prices=[0,1,2].map(b=>{
        const m=rule[2+b],words=BigInt(m)**BigInt(n);
        const bits=words===1n?0:(words-1n).toString(2).length;
        const a=v('div','board');a.append(v('b','','先回 '+b+' 位'),v('span','','每路 '+m+' 种'),
           v('strong','','共 '+(b+bits)+' 位'),
           v('span','long','正向 '+digit(words)+' 种，至少 '+bits+' 位'));
        cards.append(a);return bits+b;
      });
      const best=Math.min(...prices),winners=prices.map((p,i)=>p===best?i:-1).filter(i=>i>=0);
      [...cards.children].forEach((a,i)=>a.classList.toggle('best',winners.includes(i)));
      out.dataset.total=prices.join(',');
      out.textContent='最少 '+best+' 位。'+(winners.length===3?'三种方案打平。':'先回 '+winners.join(' 或 ')+' 位可以取得这个数。')+'相同价目适用的提前量为 '+rule[0]+' 至 '+rule[1]+' ps。';
    }
    show();
 });

 panel('vmatch',({add,bar,button,choice,line,result})=>{
    line('用一对实际请求去查两本账。I 的给定数据为 0，J 为 1。时差为正，I 先到。时差为负，J 先到。单位是 ps。');
    const c=choice(bar(),'工艺角　',zm,2,show);
    const gap=dial(bar(),'J 比 I 晚',-750,750,157,show);
    jump(button,bar(),gap,[-157,0,156,157,164,165,208,209,238,239]);
    const plot=add(v('div','timingplot')),out=result(),note=line('');
    function show(){
      const i=Number(c.value),s=Number(gap.value),r=data.samples[i][750+s],
        p=data.stages[i][0],a=Math.min(-s,0),b=Math.min(s,0);
      chart(plot,[['请求 I',[a,a+p]],['请求 J',[b,b+p]],['引脚',r[1],r[0]],['闭环',r[3],r[2]]]);
      const stat=r[0]===r[2]?'两边归到同一类。':'给定的请求和数据一样，两边的判定却不同。';
      out.classList.toggle('warn',r[0]!==r[2]);
      out.dataset.labels=r[0]+r[2];out.dataset.record=JSON.stringify(r);
      out.textContent=stat+'\n'+(r[2]==='?'?'闭环有未知态和时序告警，保留问号。':'闭环取走 '+r[4].length+' 次，从 '+r[4].map(num).join('、')+' ps 开始。');
      note.textContent='两路各宽 '+p+' ps。虚线表示时刻 0。图只画到通知结束，取走有时要晚很多。这里核对了请求，模块内部的数据到达过程还可能不同。下一课用两路全 0 再查。';
    }
    show();
 });
 panel('vdoor',({add,bar,button,line,result})=>{
    line('快冷角，数据 00，两路各宽 122 ps。第二路在 215 到门前。把第一路向左移，哪盏灯先有机会灭？');
    const h=dial(bar(),'I 早到',140,176,157,show);
    jump(button,bar(),h,[155,156,157,163,164,165]);
    const report=add(v('div','comparison')),plot=add(v('div','timingplot')),out=result();
    function show(){
       const j=Number(h.value),r=data.samples[2][j+750];
       report.replaceChildren();let lows=[];
       for(const [name,base,fall,rise,limit]of [['引脚',346,33,44,45],['闭环',339,32,43,44]]){
         const off=base-j,t=off+fall,w=215+rise-t,visible=t<=215;
         lows.push(visible?w:0);
         const el=v('div','board');
         el.append(v('b','',name+'　'+(visible?'能灭':'来不及灭')),
           v('span','',off+' 加 '+fall+' 得 '+t),
           v('span','',visible?'到 '+(215+rise)+' 又亮，熄了 '+w+' ps。最低要 '+limit+'。':'第二路在 215 已到，取消关灯。'));
         report.append(el);
       }
       chart(plot,[['引脚',r[1],r[0]],['闭环',r[3],r[2]]]);
       out.dataset.lows=lows.join(',');out.classList.toggle('warn',r.includes('?'));
       out.textContent=(r.includes('?')?'能熄一次，熄的时间却不够长。这时要保留问号。':lows[0]?'两边都能灭够时间。':lows[1]?'引脚连成一段，闭环分成两段。':'两边的通知都连成一段。')+'\n上面是用延迟算的，下面两行图是实际仿真。再试试只移 1 ps。';
    }
    show();
 });
 panel('vchoice',({add,bar,button,choice,line,result})=>{
    const m=data.choice;
    line('每一列都做同一组引脚题。再选它还得交哪些作业。凡表中没有的刻度都不参加这次比较。');
    const group=choice(bar(),'还要过　',['闭环和连续流（8 列）','只考引脚（30 列）','闭环、连续流和回放（8 列）'],0,show);
    const c=bar(),p=choice(c,'最低脉宽　',m.w.map(t=>t+' ps'),m.w.indexOf(181),show),
      d=choice(c,'最晚变化　',m.d.map(t=>t<0?'预先稳定':t===0?'在 0 变化':t+' ps'),m.d.indexOf(71),show);
    const presets=bar();for(const lag of [71,72,74,294,383])button(presets,'晚 '+lag,()=>{d.value=m.d.indexOf(lag);show()});
    const out=result(),more=line(''),list=add(v('div','question-cards')),witness=line('');
    function show(){
      const k=['both','pins','plus_replay'][group.value],i=Number(p.value),j=Number(d.value),
         a=m.tabs[k][i][j],n=m.n*(m.w.length-i)*(j+1),area=a.length?m.labels[a[0]][1]:null;
      const first=a.filter(id=>Number(m.labels[id][1])===Number(area));
      list.replaceChildren();
      out.dataset.n=n;out.dataset.good=a.join(',');out.dataset.best=first.join(',');
      out.classList.toggle('warn',!a.length);
      out.textContent='每列 '+digit(n)+' 道引脚题。合格 '+a.length+' 列。\n'+(a.length?'独立核心面积最小　'+first.map(id=>m.labels[id][0]).join('、')+'，'+area+' 平方微米。':'没有一列符合全部要求。这不能排除表外的设计。');
      more.textContent=group.value==='1'?'只计引脚试验和该列的名义检查。没有闭环成绩的列也可以参加。':group.value==='2'?'除名义、闭环和连续流检查，还要求通过按闭环实际脉宽做的独立回放。':'旧闭环与连续流记录另查。候选限于能用源码指纹对应起来的 8 列。';
      const bad=data.miss.drive;
      witness.textContent=(m.w[i]<=bad.width&&m.d[j]>=bad.change)?'淘汰 set0d0 的一笔实测　快冷角，两路各宽 '+bad.width+'，J 早 '+(-bad.skew)+'，数据 00，I 晚 '+bad.change+'。虽有一次通知，接收端却有未知态和告警。':'试试最低脉宽 181，分别选择晚 71 与晚 72。';
      a.forEach(id=>{
         const [name,value]=m.labels[id],row=v('div','cardrow candidate');
         row.classList.toggle('best',first.includes(id));
         row.append(v('b','',name),v('span','',value+' μm²'),v('span','',first.includes(id)?'最小':'合格'));list.append(row);
      });
    }
    show();
 });
 %%exchange%%
}
