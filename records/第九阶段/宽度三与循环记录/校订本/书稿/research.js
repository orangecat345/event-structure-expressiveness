/* 研究补课。两组实验逐键执行从控制器导出的转移，时差实验只读归档行。 */
(function(){
'use strict';
const machine=%%machines%%,archive=%%timecase%%;
const v=(t,cls='',txt='')=>{const a=document.createElement(t);a.className=cls;a.textContent=txt;return a};
const digit=x=>String(x).replace(/\B(?=(\d{3})+(?!\d))/g,' ');

function panel(id,fun){
  const root=document.getElementById('do-'+id),body=root.querySelector('.inside');
  const add=node=>{body.append(node);return node};
  const line=txt=>add(v('div','blurb',txt));
  const bar=()=>add(v('div','brow'));
  const result=()=>{const a=add(v('div','result'));a.setAttribute('role','status');return a};
  const button=(p,t,fn,c='')=>{let a=v('button',c,t);a.type='button';a.onclick=fn;p.append(a);return a};
  const choice=(p,title,opts,d,fn)=>{
    const l=v('label','',title),s=v('select');l.append(s);p.append(l);
    for(const [i,t] of opts.entries())s.add(new Option(t,String(i),false,i===d));
    s.onchange=fn;return s;
  };
  const boot=()=>{body.replaceChildren();fun({root,body,add,line,bar,button,choice,result})};
  root.querySelector('.again').onclick=boot;boot();
}
panel('jtable',({root,add,bar,button,result,line})=>{
  const tab=root.closest('.leaf').querySelector('table').cloneNode(true);
  const grid=add(v('div','benchgrid'));grid.append(tab);
  const hist=['','b','d','c','da','ca','cb','F'];
  const next=[{b:1,d:2,c:3},{},{a:4},{a:5,b:6},{},{b:7},{a:7},{}];
  let route=[[0,0]],steps=[],past=[];
  const actions=[];
  const ctr=bar();
  for(const [i,t] of ['甲','乙'].entries()){
    const p=v('div','keyset');p.append(v('b','',t));
    for(const a of 'abcd'){
      let node=button(p,a,()=>{
        const h=route.at(-1).slice();h[i]=next[h[i]][a];
        route.push(h);steps.push(t+a);show();
      });
      node.setAttribute('aria-label',t+'写'+a);actions.push({node,i,a});
    }
    ctr.append(p);
  }
  const tools=bar(),back=button(tools,'退一步',()=>{route.pop();steps.pop();show()});
  const keep=button(tools,'记下这条路，重新走',()=>{
    past.unshift([steps.join('、'),route.map(value).join(' → ')]);
    past=past.slice(0,4);route=[[0,0]];steps=[];show();
  });
  const out=result(),saved=line('');
  line('第一张纸写过 d，第二张写过 cb 时，看交点是不是 7。灰色按钮表示本表没有这条边。');
  function cell([r,c]){return tab.rows[1+r].cells[1+c]}
  function value(h){return cell(h).textContent}
  function show(){
    const h=route.at(-1);
    tab.querySelectorAll('.lit').forEach(a=>a.classList.remove('lit'));
    for(const a of [cell(h),tab.rows[h[0]+1].cells[0],tab.rows[0].cells[h[1]+1]])a.classList.add('lit');
    for(const {node,i,a} of actions)node.disabled=next[h[i]][a]===undefined;
    back.disabled=keep.disabled=route.length===1;
    out.textContent='甲 '+(hist[h[0]]||'空')+'　乙 '+(hist[h[1]]||'空')+'　　当前码 '+value(h)+'\n'+route.map(value).join(' → ');
    saved.textContent=past.map(([a,b])=>a+'　'+b).join('\n');
  }
  show();
});

for(const n of [3,5])panel(n===3?'jswap':'jtapes',({bar,line,add,result,button})=>{
  const data=machine[n],t=data.tapes;
  let order=[],pos=[0,0,0],s=data.start,seen=new Set(),route=[];
  const desks=[0,1,2].filter(i=>t[i].length);
  line('纸带不能倒着读。选一台让它前进一步。也可以点示例直接走到指定位置。');
  const deck=add(v('div','deck'));
  const rows=desks.map(i=>{
    const d=v('div','taperow');
    const go=button(d,'',null,'advance');go.onclick=()=>{step(i);show()};
    const cells=v('div','tape');
    t[i].forEach((a,j)=>{const u=v('span','',String(a));u.title='第 '+(j+1)+' 格';cells.append(u)});
    d.append(cells);deck.append(d);return {go,cells,i};
  });
  function step(i){
    const a=t[i][pos[i]++],dst=data.transitions[s][i][a];
    if(!Number.isInteger(dst))throw Error('没有这个换码键');
    s=dst;order.push(i);route.push(['XYZ'[i]+a,s]);
  }
  function until(i,k){while(pos[i]<k)step(i)}
  function base(){
    order=[];s=data.start;pos=[0,0,0];route=[];
    if(n===3){until(1,4);until(2,6);until(1,6)}
  }
  const ctr=bar();
  const undo=button(ctr,'退一步',()=>{
    const target=order.slice(0,-1);
    s=data.start;pos=[0,0,0];route=[];order=[];target.forEach(step);show();
  });
  button(ctr,'复位',()=>{order=[];route=[];pos=[0,0,0];s=data.start;show()});
  const quick=bar();
  if(n===3){
    button(quick,'走到 1750',()=>{base();show()});
    for(const i of [1,2])button(quick,i===1?'Y7 先还':'Z7 先还',()=>{base();[i,3-i,1,2].forEach(step);show()});
  }else{
    function preset(i,last=false){
      base();[0,1,2].forEach(a=>until(a,4));
      const rest=[0,1,2].filter(a=>a!==i);
      if(i>=0){until(i,16);rest.forEach(a=>until(a,8));until(i,20)}
      if(!last)rest.forEach(a=>until(a,16));
      rest.forEach(a=>until(a,20));show();
    }
    button(quick,'全到 16 再读完',()=>preset(-1));
    for(const i of [0,1,2])button(quick,'XYZ'[i]+' 先收尾',()=>preset(i));
    button(quick,'X 收尾后，Y 直接读完',()=>preset(0,true));
  }
  const out=result();
  const det=add(v('details')),sum=v('summary','','核对做过的每一步'),log=v('div','steplog');
  det.append(sum,log);
  line('这里只装入两组指定纸带会用到的换码键。编号取自随书控制表。点“复位”保留已找到的末码，点“重来”清空。');
  function show(){
    for(const {go,cells,i} of rows){
      const z=pos[i],done=z===t[i].length;
      go.textContent='XYZ'[i]+(done?' 完成':' 读 '+t[i][z]);
      go.disabled=done;
      Array.from(cells.children).forEach((a,j)=>a.className=j<z?'past':j===z?'cursor':'');
    }
    const completed=pos.every((w,i)=>w===t[i].length);
    if(completed)seen.add(s);
    const partial=route.slice(-4).map(([a,b])=>a+' → '+b).join('，');
    out.textContent='已走 '+order.length+' 步　'+(completed?'末码 ':'当前码 ')+s+(partial?'\n'+partial:'')+'\n已找到 '+seen.size+' / '+(n===3?2:5)+' 个末码'+(seen.size?'　'+Array.from(seen).join('、'):'');
    log.textContent='复位　'+data.start+'\n'+route.map(([a,b],i)=>(i+1)+'　'+a+'　'+b).join('\n');
    undo.disabled=!order.length;
  }
  if(n===3)base();
  show();
});

panel('jlight',({bar,choice,add,line,result,button})=>{
  line('勾选要额外报告的登记灯。先按 W 上限读最低码数，再看预算能承担哪一档。');
  const desk=add(v('div','switches')),m=[];
  for(const i of [0,1,2]){
    const r=v('div','brow');r.append(v('strong','','XYZ'[i]+' 台'));
    for(let j=0;j<3;j++){
      let l=v('label'),a=v('input');a.type='checkbox';a.setAttribute('aria-label','XYZ'[i]+' 窗口 '+(j+1));
      a.onchange=show;l.append(a,' 窗 '+(j+1));r.append(l);m.push(a);
    }
    desk.append(r);
  }
  const toys=bar();
  for(const s of ['000','001','122','123','222'])button(toys,s,()=>{m.forEach((x,i)=>x.checked=i%3<Number(s[Math.floor(i/3)]));show()});
  const c=bar(),w=choice(c,'宽度上限 ',['1','2','3','4','5','6','7','8'],2,show);
  const b=choice(c,'总位数 ',['17','18'],0,show);
  const l=v('label','','保留 '),r=v('input');r.type='number';r.min=0;r.max=262144;r.step=1;r.value=0;r.oninput=show;l.append(r,' 码');c.append(l);
  const tools=bar();for(const x of [0,240,241])button(tools,'留 '+x,()=>{r.value=x;show()});
  const out=result(),extra=line('');
  function show(){
    const k=[0,1,2].map(i=>m.slice(i*3,i*3+3).filter(a=>a.checked).length).sort((x,y)=>x-y);
    const [a,d,e]=k.map(x=>2*x);
    const n=(50+a)*(50+d)*(50+e),g=(50+a)*(50+d);
    const prs=[(52+e)*(g+16),n+g+3425+13*(a+d)+39*e,n+6079+39*(a+d+e)];
    const values=[(52+a)*(52+d)*(52+e),(52+e)*(g+78),Math.min(...prs),n+1196,n+692,n+418,n+96,n];
    const res=r.valueAsNumber,limit=2**(17+Number(b.value));
    if(!Number.isInteger(res)||res<0||res>limit){out.textContent='保留码数须为 0 到 '+limit+' 之间的整数。';extra.textContent='';return}
    const budget=limit-res,first=values.findIndex(x=>x<=budget),cost=values[Number(w.value)],margin=budget-cost;
    out.textContent='灯数 '+k.join('')+'　最低价 '+digit(cost)+' 码　'+Math.ceil(Math.log2(cost))+' 位\n可用 '+digit(budget)+' 码，'+(margin<0?'还差 '+digit(-margin):'还剩 '+digit(margin))+' 码。\n'+(first<0?'八档都装不下。':'预算内最窄可选第 '+(first+1)+' 档。');
    extra.textContent='第三档的三种方案　'+prs.map((v,i)=>'PRS'[i]+' '+digit(v)).join('　')+'。最低的是 '+'PRS'[prs.indexOf(values[2])]+'。';
  }
  show();
});

panel('jpairs',({bar,button,line,result})=>{
  line('点一个末码，把它从 0 翻到 1 或从 1 翻到 0。看固定清单怎么变。');
  const ctr=bar(),a=[0,1,1],names=['ABC','ACB','CAB'];
  const buttons=names.map((t,i)=>button(ctr,'',()=>{a[i]^=1;show()}));
  const out=result();
  function show(){
    const q=[];
    if(a[0]!==a[1])q.push('B 和 C');
    if(a[1]!==a[2])q.push('A 和 C');
    buttons.forEach((b,i)=>{b.textContent=names[i]+'　'+a[i];b.setAttribute('aria-pressed',String(!!a[i]))});
    out.textContent='末码有 '+new Set(a).size+' 种。事先要列 '+q.length+' 对。'+(q.length?'\n'+q.join('，')+'。':'三条路的答案一样。');
  }
  show();
});
panel('jrelay',({bar,button,line,result,choice,add})=>{
  line('只读每轮的入场、翻面、退出三格。最后一轮翻面就停。下方两个例子会切回两人两轮。走完示例后，让乙把余下的动作做完。');
  const cfg=bar(),q=choice(cfg,'人数 ',['2','3','4','5'],0,reset),r=choice(cfg,'轮数 ',['1','2','3','4','5','6','7','8','9','10'],1,reset);
  const cards=add(v('div','cards')),tools=bar();
  let u=[],trace=[],actions=[],owner=-1,buttons=[],count=0,rounds=0;
  const undo=button(tools,'退一步',()=>{const old=actions.slice(0,-1);reset();old.forEach(step);show()});
  button(tools,'回到桌外',reset);
  const presets=bar();
  for(let h=0;h<2;h++)button(presets,h?'先退再翻':'先翻再退',()=>{
    q.value='0';r.value='1';reset();
    [0,0,1,h?0:1,h?1:0,0,0].forEach(step);show();
  });
  const out=result(),note=line('');
  const who='甲乙丙丁戊',status=['桌外','已入场','已翻面'],act=['入场','翻面','退出'];
  function step(i){
    const name=act[u[i]%3];actions.push(i);
    if(u[i]%3===2&&(owner===i||owner>=0&&u[owner]%3===1))owner=-1;
    u[i]++;
    if(u[i]%3===1&&owner<0&&u.every(x=>x%3!==0))owner=i;
    trace.push(who[i]+name);
  }
  function reset(){
    count=2+Number(q.value);rounds=1+Number(r.value);owner=-1;
    actions=[];trace=[];u=Array(count).fill(0);cards.replaceChildren();
    buttons=u.map((_,i)=>button(cards,'',()=>{step(i);show()}));
    show();
  }
  function show(){
    const done=u.every(x=>x===rounds*3-1);
    buttons.forEach((b,i)=>{
      b.disabled=u[i]===rounds*3-1;
      b.className=owner===i?'holds':'';
      b.textContent=who[i]+'　第 '+(1+Math.floor(u[i]/3))+' 轮\n'+status[u[i]%3]+(owner===i?(u[i]%3===2?' · 夹牢':' · 暂夹'):'')+'\n'+(b.disabled?'结束':'下一步　'+act[u[i]%3]);
    });
    const n=count*(count-1)/2*(3*rounds*rounds-2*rounds);
    out.textContent=(done?'最终':'现在')+'　'+(owner<0?'没人夹':who[owner]+(u[owner]%3===1?'暂夹':'夹牢'))+'。\n这批纸带的可能末码有 '+count+' 个，固定清单要 '+n+' 对。';
    undo.disabled=!trace.length;
    note.textContent=trace.join('，')||'每轮用第 7、8、9 格来玩。这里的机器宽度上限是 '+(2**count-1)+'，码总数达到该档最低价。';
  }
  reset();
});
%%seven%%

panel('jtime',({bar,choice,button,line,result,add})=>{
  const names=['ssg_v0p81_-40c','ssg_v0p81_125c','ffg_v0p99_-40c','ffg_v0p99_125c'];
  const variants=['raw','aset0d0','set0d0'];
  line('既有第 06 轮 FIFO 仿真。只选数据 I 为 0、J 为 1 的扫点，时间单位 ps。图中以较晚的实际请求上升为 0。');
  const ctr=bar(),corner=choice(ctr,'工艺角 ',['慢冷　0.81 V，−40 °C','慢热　0.81 V，125 °C','快冷　0.99 V，−40 °C','快热　0.99 V，125 °C'],0,show);
  const variant=choice(ctr,'电路 ',['原件','最小面积','加缓冲版'],0,show);
  const sl=bar(),l=v('label','slide','测试台时差'),input=v('input'),txt=v('b');
  input.type='range';input.min=-4000;input.max=4000;input.step=25;input.value=500;input.oninput=show;l.append(input,txt);sl.append(l);
  const c=bar();for(const x of [-500,0,375,400,425,500,525,600])button(c,String(x),()=>{input.value=x;show()});
  const plot=add(v('div','timingplot')),out=result(),foot=line('');
  function show(){
    const d=Number(input.value),axis=names[corner.value],design=variants[variant.value];
    const [n,sg,w0,w1,a,b,m,e,takes,outputs,label]=archive[axis][design][(d+4000)/25];
    const x=Math.min(-sg,0),y=Math.min(sg,0);
    const waves=[[[x,x+w0]],[[y,y+w1]],[[a,a+b]]];if(m>=0)waves[2].push([m,m+e]);
    const min=Math.min(-100,x,y)-30,max=Math.max(...waves.flat().map(p=>p[1]))+30,pos=t=>100*(t-min)/(max-min);
    txt.textContent=d+' ps';
    plot.replaceChildren();
    waves.forEach((w,i)=>{
      const row=v('div','signal');
      row.append(v('b','',['请求 I','请求 J','通知'][i]));
      const track=v('div','track');
      const marker=v('i','zero');marker.style.left=pos(0)+'%';track.append(marker);
      w.forEach(([l,r])=>{let pulse=v('i','pulse');pulse.style.left=pos(l)+'%';pulse.style.width=(pos(r)-pos(l))+'%';track.append(pulse)});
      row.append(track);plot.append(row,v('div','numeric',w.map(([a,b])=>'['+a+', '+b+')').join('、')));
    });
    out.classList.toggle('warn',label!=='1');
    out.textContent='扫点 '+n+'　实测 J 相对 I 的时差 '+sg+' ps。\n'+(label==='?'?'含未知态和时序告警，待判。图上是日志记录的区间，不能据此认定完整双取。':(label==='2'?'重复取数。':'单次通过。')+'通知 '+waves[2].length+' 次，取数 '+takes+' 次，末级输出 '+outputs+' 次。');
    foot.textContent='每次选中一条已保存的事务。三行共用时间刻度，虚线是时刻 0。改变时差会调整横轴范围。只给定已有采样点，未做插值。';
  }
  show();
});
%%timed%%
})();
