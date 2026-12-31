/* 按实测查记录，按模型算承诺。两类结果分开给读者。嵌套在 timed.js 块内。 */
{
 const lesson=%%exchangeData%%;
 const toMoney=x=>(x/1000).toFixed(3);
 const deadline=(u,z)=>Math.min(Math.max(79,239-u),Math.max(80,240-z));
 const eq=(name,b)=>name+(b?'　是':'　否');
 const badge=(parent,title,txt,ok=false)=>{
    const card=v('div','board'+(ok?' best':''));card.append(v('b','',title),v('span','',txt));parent.append(card);
    return card;
 };
 function fill(el,val){
    el.value=String(val);
    if(el.type==='range')el.nextElementSibling.textContent=num(val)+' ps';
 }
 panel('mslip',({bar,button,choice,line,result,add})=>{
    line('第 11 轮引脚试验。两路同时到，数据 00。把一边固定在 131 皮秒，先猜较短那一边能走到哪儿。');
    const row=bar(),corner=choice(row,'试验角　',zm,0,reset),side=choice(row,'较短的按钮　',['I','J'],0,reset);
    const w=dial(bar(),'亮多久',1,96,47,reset);
    jump(button,bar(),w,[46,47,75,76]);
    const pick=bar();
    ['没留下标志','只留了标志','还送来脉冲'].forEach((s,i)=>button(pick,s,()=>show(i)));
    const out=result(),cards=add(v('div','comparison')),plot=add(v('div','')),after=line('');
    function reset(){
       out.dataset.row='';out.dataset.label='';out.classList.remove('warn');
       cards.replaceChildren();plot.replaceChildren();after.textContent='';
       out.textContent='先选一种预测，再看这一笔的内部记录。';
    }
    function show(guess){
       const c=+corner.value,k=+side.value,z=+w.value;
       const [,,,n,t,l,h,a,b,p,q]=lesson.entry[192*c+96*k+z-1];
       const flag=[a,b][k],path=[p,q][k];
       const answer=flag<0?0:path.length?2:1;
       out.classList.toggle('warn',answer!==guess);out.dataset.row=n;out.dataset.label=t;
       out.textContent=(answer===guess?'猜对了。':'看一看两条路。')+zm[c]+'角，第 '+n+' 笔。\n短的一边'+['没有写入标志。','写入了标志，延迟链上没有脉冲。','既留了标志，也送来一段脉冲。'][answer];
       cards.replaceChildren();
       for(const [i,f]of [a,b].entries())badge(cards,'IJ'[i]+' 的标志',f<0?'未写入':'在 '+f+' 皮秒写入',f>=0);
       chart(plot,[['I 链',p],['J 链',q],['通知',t==='M'?[]:[l,l+h],t]]);
       const rows=plot.querySelectorAll('.numeric');
       if(!p.length)rows[0].textContent='空';if(!q.length)rows[1].textContent='空';
       after.textContent=(l<0?'两枚标志没有凑齐。':'通知高了 '+h+' 皮秒。')+(t==='?'?'有未知态或时序告警，不能算通过。':'')+'只看到本笔归还开始之前。';
    }
    reset();
 });
 panel('mskew',({add,bar,button,choice,line,result})=>{
    line('看第 10 轮实测。J 宽 130，固定角和 I 的宽度，先看两头。');
    const controls=bar(),corner=choice(controls,'试验角　',zm,0,reset),width=choice(controls,'I 宽　',['131','132'],0,reset);
    const table=add(v('div','clockboard')),ask=bar();
    button(ask,'只看两头，能保证吗',()=>reveal(true));
    button(ask,'揭开中间一笔',()=>reveal(false));
    const out=result(),hint=line('');
    function reset(){paint(false,false)}
    function reveal(explain){paint(true,explain)}
    function paint(open,explain){
       const c=+corner.value,i=+width.value;
       const slice=lesson.tilt.slice(6*c+3*i,6*c+3*i+3);table.replaceChildren();
       slice.forEach(([,,s,n,t,l,h])=>{
         const masked=s===1&&!open;
         badge(table,'I 早 '+s+' 皮秒',masked?'先盖住这一笔':(l+' 到 '+(l+h)+'\n高 '+h+' 皮秒\n第 '+n+' 笔\n'+(t==='1'?'通过':'有告警，待判')),!masked&&t==='1');
       });
       const ok=slice.every(r=>r[4]==='1');
       out.dataset.labels=open?slice.map(r=>r[4]).join(''):'';
       out.classList.toggle('warn',open&&!ok);
       out.textContent=open?(explain?'仅看两端，推不出中间的答案。\n':'')+(ok?
          '这三笔都通过。这里只核实了这三张记录。':'中间只有 138 皮秒，离 139 差一格。这笔有告警，三笔全部合格的承诺就不能签。'):
          '如果把 I 早到的上限写成 2，中间有没有可能少一格？';
       hint.textContent=open?'保持其他条件不变，换 I 的宽度。两次都是实际读数，没有在端点间插值。':'';
    }
    reset();
 });
 panel('mwidth',({add,bar,button,choice,line,result})=>{
    line('用原件的两套路径规则作保证。每次复位，只办一笔。按整数皮秒计算。');
    const u=dial(bar(),'I 最多早 U',0,240,85,show),z=dial(bar(),'J 最多早 V',0,240,85,show),d=dial(bar(),'数据最晚 D',0,241,154,show);
    const control=bar();
    const price=choice(control,'怎么算钱　',['两边同价','右边双倍','左边双倍','两边同宽同价'],0,show);
    const picks=bar();
    for(const [caption,a,b,k]of [['原题',85,85,154],['I 不早',0,85,154],['晚一格',85,85,155],['大时差',180,180,79]])
       button(picks,caption,()=>{fill(u,a);fill(z,b);fill(d,k);show()});
    const cap=line(''),panel=add(v('div','comparison')),out=result();
    function show(){
       const U=+u.value,V=+z.value,D=+d.value,m=+price.value;
       const x=Math.max(52,U-33),y=Math.max(52,V-34),now=deadline(U,V);
       cap.textContent='先保标志和时差，X 至少 '+x+'，Y 至少 '+y+'。两只钟给出的数据上限是 '+now+'。';
       panel.replaceChildren();out.classList.toggle('warn',D>now);
       if(D>now){
           out.dataset.min='';out.dataset.menu='';
           out.textContent='最迟变化超过上限 '+(D-now)+' 皮秒。无论怎样增加宽度，都不能在这套规则下保证通过。';return;
       }
       const raw=[[x,Math.max(y,131)],[Math.max(132,x),y]];
       if(!U)raw.push([Math.max(131,x),Math.max(82,y)]);
       const options=raw.filter(([p,q],i)=>!raw.some(([r,s],j)=>r<=p&&s<=q&&(r<p||s<q||j<i)));
       const total=([p,q])=>m===3?2*Math.max(p,q):(m===2?2:1)*p+(m===1?2:1)*q;
       const amount=Math.min(...options.map(total));
       const solution=options.filter(a=>total(a)===amount);
       let plans=solution.map(a=>m===3?[amount/2,amount/2]:a);if(m===3)plans=plans.slice(0,1);
       for(const pair of options)badge(panel,'X '+pair[0]+'　Y '+pair[1],(m===3?'都补到 '+Math.max(...pair)+'，':'')+'花费 '+total(pair),total(pair)===amount);
       out.dataset.min=amount;out.dataset.menu=options.map(p=>p.join(',')).join('|');
       out.textContent='最省的配法　'+plans.map(p=>'('+p.join('，')+')').join(' 或 ')+'。\n最低花费 '+amount+'。'+(U?'I 可能提前，两张 1 不能互补。':'I 不会先到，两张 1 也能配。')+'这里算宽度费用，不能据此说周期缩短了多少。';
    }
    show();
 });
 // 左边先打包，右边只能使用收到的编号和自己手上的条件。
 const base=(cards,k)=>cards.reduce((n,t,i)=>n+t*k**i,0);
 const unpack=(n,k)=>[0,1,2,3].map(i=>Math.floor(n/k**i)%k);
 const weak=Array.from({length:81},(_,i)=>unpack(i,3)).filter(row=>row.includes(0))
           .sort((a,b)=>a.indexOf(0)-b.indexOf(0)||base(a,3)-base(b,3));
 function send(X,late){
    const c=Math.min(...X)+33;
    if(late){
       if(c<99)return 0;
       const flags=base(X.map(t=>+(t>=132)),2);
       return c>=160?flags+1:17+15*(c-99)+flags;
    }
    if(c<85)return 0;
    const row=X.map(t=>+(t>=131)+(t>=132));
    return c>=98?1+base(row,3):82+65*(c-85)+weak.findIndex(a=>a.join()===row.join());
 }
 function receive(message,late){
    if(!message)return null;
    if(late)return message<17?[unpack(message-1,2),160]:
       [unpack((message-17)%15,2),99+Math.floor((message-17)/15)];
    return message<82?[unpack(message-1,3),98]:
       [weak[(message-82)%65],85+Math.floor((message-82)/65)];
 }
 function grade(Y,U,V,D,decoded){
    if(!decoded)return '回信说这一组都不行';
    if(Math.min(...Y)<52)return '右边有一路不到 52';
    if(V>Math.min(...Y)+34)return 'J 的提前量太大';
    if(D>deadline(U,V))return '数据可能太晚';
    if(U>decoded[1])return 'I 的提前量太大';
    const i=Y.findIndex((y,j)=>y<131&&(U>98?!decoded[0][j]:decoded[0][j]<2&&(U>0||decoded[0][j]===0||y<82)));
    return i<0?'':'第 '+(i+1)+' 部卡片不配';
 }
 function say(x){
    return x.toString(2).padStart(10,'0').split('').reverse().join('');
 }
 panel('mtip',({add,button,bar,result,line})=>{
    line('让同桌背对左半张表。U、V 从 0 到 160。改好一格，再拆开信看。');
    const matrix=add(v('div','xytable'));
    const number=(parent,label,d,min,max)=>{
       let t=v('label','number',label),x=v('input');
       x.type='number';x.min=min;x.max=max;x.value=d;x.step=1;x.inputMode='numeric';
       x.setAttribute('aria-label',label);t.append(x);parent.append(t);x.oninput=show;return x;
    };
    const fields=[['左',65,131,132,132],['右',131,131,52,52]].map(([title,...a])=>{
       const c=v('div','board');matrix.append(c);return a.map((d,i)=>number(c,title+(i+1),d,1,9999));
    });
    const controls=bar(),u=number(controls,'U',98,0,160),z=number(controls,'V',85,0,160),d=number(controls,'D',141,0,9999);
    const presets=bar();
    button(presets,'对调左一和左三',()=>{let [a,,b]=fields[0];[a.value,b.value]=[b.value,a.value];show()});
    button(presets,'改为左一 64',()=>{fields[0][0].value=64;show()});
    button(presets,'试 U 大于 98',()=>{set([66,131,132,132],[131,131,52,52],99,85,140)});
    function set(a,b,U,V,D){[...fields.flat(),u,z,d].forEach((x,i)=>x.value=[...a,...b,U,V,D][i]);show()}
    const wire=add(v('div','wire')),out=result(),after=line('');
    const expl=add(v('details','note'));expl.append(v('summary','','十位怎样变成一个数'),v('p','','按发送顺序，十位的分量是 1、2、4、8，依次翻倍到 512。把收到 1 的位置的分量加起来。编号 0 专门留给这一组全不行。第一种问法下，若时差数达到 98，四张左卡依次乘 1、3、9、27，加起来再加 1 就是编号。其余情况先按时差分组，再在组内编号。'));
    function show(){
       wire.replaceChildren();after.textContent='';
       if([...fields.flat(),u,z,d].some(x=>x.value===''||!x.validity.valid)){
          out.textContent='请填整数。两列宽度填 1 到 9999，U、V 填 0 到 160，D 填 0 到 9999。';
          out.classList.add('warn');out.dataset.code='';out.dataset.good='';return;
       }
       const [X,Y]=fields.map(a=>a.map(e=>+e.value)),U=+u.value,V=+z.value,D=+d.value,late=U>98;
       const m=send(X,late),reply=receive(m,late),why=grade(Y,U,V,D,reply),code=Number(late)+' '+say(m);
       out.dataset.code=code;out.dataset.good=why?'0':'1';out.dataset.number=m;
       wire.setAttribute('aria-label','先问再答，传送顺序 '+code);
       for(const bit of code.replace(' ',''))wire.append(v('b','',bit));
       out.classList.toggle('warn',!!why);
       out.textContent='同桌先说 '+Number(late)+'。左边回信的编号是 '+m+'。\n'+
         (reply?(late?'有没有 2 卡　':'收到的卡号　')+reply[0].join(' ')+'。这组里 I 最多早 '+reply[1]+'。\n':'')+
         (why?'不能保证。'+why+'。':'四部都通过。');
       after.textContent='橙色是问话，绿色是回答。从左到右，先送个位。'+(late?'这一组只问哪几格是 2 卡。':'即使能早 160，这一组最多只问到 98。');
    }
    show();
 });
 panel('mgeneral',({line,bar,button,add,result})=>{
    line('同桌负责最后回答，U、V 的上限仍是 160。试着找一次机器加一部，位数却加了两位的情形。');
    const row=bar(),n=v('input'),count=v('b');row.classList.add('slide');
    n.type='range';n.min=1;n.max=40;n.step=1;n.value=4;n.setAttribute('aria-label','机器部数');n.oninput=show;
    row.append(v('span','','机器'),n,count);
    const tabs=bar();
    for(const k of [1,2,4,9,20,40])button(tabs,k+' 部',()=>{n.value=k;show()});
    const blocks=add(v('div','clockboard')),out=result(),foot=line('');
    const bits=x=>(x-1n).toString(2).length;
    function show(){
       const k=BigInt(n.value),p=3n**k,q=75n*(2n**k-1n),s=1n+p+q,letters=1n+2n**k+(p-2n**k)*76n;
       count.textContent=n.value+' 部';blocks.replaceChildren();
       badge(blocks,'基本题',digit(p));badge(blocks,'提高门槛',digit(q));badge(blocks,'再留一格','1');
       out.dataset.numbers=[s,bits(s),letters,bits(letters)].join(',');
       out.textContent='至少分开 '+digit(s)+' 段对话。最坏需要 '+bits(s)+' 位。\n左边独自寄信要分开 '+digit(letters)+' 种，需 '+bits(letters)+' 位。';
       foot.textContent='比一比。'+(k===4n?'第 257 页的一问十答正好够。':'位数取刚能装下所有记录的整数。一般的上界允许问话和答话不等长。')+'这条结论有输入范围，不能随意换上限。';
    }
    show();
 });
 const tbl=data.choice,cols=tbl.labels.flatMap((r,i)=>r[3]===null?[]:[i]);
 const units=tbl.labels.map(row=>Math.round(1000*Number(row[1])));
 const orders=[];
 tbl.tabs.both.forEach((r,i)=>r.forEach((q,j)=>{if(q.length)orders.push([tbl.w[i],tbl.d[j],q])}));
 const witness=([w,d])=>'脉宽至少 '+w+'，'+(d<0?'预先稳定':'最晚变化 '+d);
 function evaluate(pair){
    let ratio=null,extra=null,first=null,missing=0;
    for(const [w,d,q]of orders){
       const ok=q.filter(z=>pair.includes(z));
       if(!ok.length){first??=[w,d];missing++;continue}
       const actual=Math.min(...ok.map(i=>units[i])),smallest=Math.min(...q.map(i=>units[i]));
       const row={order:[w,d],actual,smallest};
       if(!ratio||actual*ratio.smallest>ratio.actual*smallest)ratio=row;
       if(!extra||actual-smallest>extra.actual-extra.smallest)extra=row;
    }
    return {pair,missing,first,ratio,extra};
 }
 const combos=cols.flatMap((a,i)=>cols.slice(i+1).map(b=>evaluate([a,b])));
 const library=combos.filter(x=>x.missing===0);
 const bestRatio=library.filter(({ratio:a})=>library.every(({ratio:b})=>a.actual*b.smallest<=b.actual*a.smallest));
 const bestExtra=library.filter(({extra:a})=>library.every(({extra:b})=>a.actual-a.smallest<=b.actual-b.smallest));
 panel('mbudget',({add,line,bar,button,choice,result})=>{
    line('用第 240 页同一张表。挑两件，先看能接下几种要求。全部合格后，再看最坏的一单。');
    const names=cols.map(i=>i+'　'+tbl.labels[i][0]),controls=bar();
    const p=choice(controls,'第一件　',names,2,show),q=choice(controls,'第二件　',names,3,show);
    const actions=bar(),cards=add(v('div','comparison')),out=result(),foot=line('');
    for(const [a,b]of [[3,6],[2,12],[2,13],[2,16]])button(actions,a+' 和 '+b,()=>{p.value=cols.indexOf(a);q.value=cols.indexOf(b);show()});
    const glossary=add(v('details','note'));
    const winning=z=>z.map(x=>x.pair.join(' 和 ')).join(' 或 ');
    glossary.append(v('summary','','看过自己挑的，再看全部组合'),v('p','',combos.length+' 种搭配中，有 '+library.length+' 种能满足这 168 种要求。按最坏面积比选 '+winning(bestRatio)+'。按最大额外面积选 '+winning(bestExtra)+'。第 0、1 列各自从没入选，只能由另一件独自承担。'));
    function show(){
       const pair=[cols[p.value],cols[q.value]].sort((a,b)=>a-b),pick=combos.find(z=>z.pair.join()===pair.join());
       cards.replaceChildren();foot.textContent='';
       out.dataset.missed='';out.dataset.ratio='';out.dataset.extra='';out.classList.toggle('warn',!pick||pick.missing>0);
       if(!pick){out.textContent='两件是同一列。请选两个不同的编号。';return}
       out.dataset.missed=pick.missing;
       if(pick.missing){
          out.textContent='能接 '+(168-pick.missing)+' 种，漏掉 '+pick.missing+' 种。\n例如　'+witness(pick.first)+'。';return;
       }
       const {ratio:r,extra:e}=pick;
       out.dataset.ratio=r.actual+','+r.smallest;out.dataset.extra=e.actual-e.smallest;
       const explain=y=>witness(y.order)+'。从 '+toMoney(y.smallest)+' 到 '+toMoney(y.actual)+'。';
       badge(cards,'倍数最大的一单',explain(r),bestRatio.includes(pick));
       badge(cards,'多花最多的一单',explain(e),bestExtra.includes(pick));
       out.textContent='168 种都接得住。最坏面积约为基准的 '+(r.actual/r.smallest).toFixed(4)+' 倍。最多多花 '+toMoney(e.actual-e.smallest)+' 平方微米。';
       foot.textContent='两项分别找最坏情况。底色加深表示这一项已达到 28 种搭配中的最优值。';
    }
    show();
 });
 const pairs=Object.keys(lesson.orders).sort();
 const cells=Array.from({length:16},(_,i)=>''+Math.floor(i/4)+(i%4));
 const points1=['00','12','13','21','23','31','32'],points2=['00','01','12','20','23','31','33'];
 const symmetric=cells.filter(x=>points1.includes(x)!==points2.includes(x));
 const orders2=pairs.flatMap(p=>pairs.map(q=>[p,q]));
 const fits=(w,r)=>r.every((p,i)=>p.includes(w[i]));
 function gridwork(key,base,start){
    panel(key,({bar,button,add,result,line})=>{
       const keep=base.length>0;
       line(keep?'六个深色点已经替你保留。试在空白格补一个点，让漏掉的订单尽量少。':'点格子放下或擦掉一个点。每张订单选两行和两列，四个格子里有一点就能接单。');
       const tools=bar(),grid=add(v('div','dotmatrix')),btn=new Map(),out=result(),pick=bar();
       let active=new Set(start),page=0,capacity=keep?1:16;
       grid.append(v('b','','行 / 列'));
       for(let i=0;i<4;i++)grid.append(v('b','',i));
       for(let r=0;r<4;r++){
          grid.append(v('b','',r));
          for(let j=0;j<4;j++){
             const k=''+r+j,b=button(grid,'',()=>{
                if(active.has(k))active.delete(k);
                else{
                   if(keep&&active.size-base.length>=capacity){
                      const old=Array.from(active).find(x=>!base.includes(x));active.delete(old);
                   }
                   active.add(k);
                }
                page=0;show();
             });
             b.setAttribute('aria-label','行 '+r+' 列 '+j);b.disabled=base.includes(k);btn.set(k,b);
          }
       }
       const next=button(pick,'看下一张漏单',()=>{page++;show()});
       function preset(a,c=1){active=new Set(a);capacity=c;page=0;show()}
       if(keep){
          button(tools,'只补一个',()=>preset(base));
          button(tools,'允许补两个',()=>preset(base,2));
          button(pick,'揭开一种补法',()=>preset(base.concat(['02','10']),2));
       }else{
          button(tools,'清空',()=>preset([],16));
          button(tools,'按书上摆',()=>preset(points1,16));
          button(tools,'擦掉 31',()=>preset(points1.filter(x=>x!=='31'),16));
       }
       const msg=line('');
       function show(){
          const bad=orders2.filter(order=>!Array.from(active).some(k=>fits(k,order)));
          const order=bad.length?bad[page%bad.length]:null;
          next.disabled=bad.length<=1;
          for(const [x,b]of btn){
             const on=active.has(x);
             b.setAttribute('aria-pressed',String(on));b.textContent=on?'●':order&&fits(x,order)?'×':'·';
             b.classList.toggle('hole',!!order&&fits(x,order));
             b.title=(on?'已选 ':'未选 ')+x;
          }
          out.dataset.count=active.size;out.dataset.missed=bad.length;
          out.dataset.order=order?order.join(','):'';
          out.classList.toggle('warn',bad.length>0);
          out.textContent=(keep?'允许补 '+capacity+' 个，已补 '+(active.size-base.length)+' 个。':'用了 '+active.size+' 个点。')+'能接 '+(36-bad.length)+' 张。\n'+(order?'还漏 '+bad.length+' 张。例如行 '+order[0]+'、列 '+order[1]+'，四个叉都是空的。':'全部接住了。');
          msg.textContent=keep?(capacity===1?'点另一个格子可移动补上的点。仔细看看行 02 与行 13，它们能共用一个点吗？':'再点新格子会移走较早补的点。'):(bad.length?'试着让任意两行的点合起来占到至少三列。':active.size===7?'七点已达到这道题的最小值。试试擦去一点。':'看看能不能再省掉一个点。');
       }
       show();
    });
 }
 gridwork('mbox',[],points1);
 gridwork('mcommon',symmetric,symmetric);
 const price4=[3,6,12,13].map(i=>units[i]);
 const area=plan=>Array.from(plan,c=>price4[+c]).reduce((x,y)=>x+y,0);
 const book=[];
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)book.push(''+a+b+c+((9-a-b-c)%3));
 for(let i=0;i<4;i++)for(let a of '12')book.push('3333'.slice(0,i)+a+'3333'.slice(i+1));
 const lists=[book,...lesson.frontier.map(f=>f[2])];
 panel('mstar',({bar,choice,button,line,add,result})=>{
    line('每一路选一对。先翻书上的蓝册和绿册，再看换了零件名字的三本。表里给出各库能接单的最便宜一套。');
    const row=bar(),menus=['01','02','13','23'].map((s,i)=>choice(row,'第 '+(i+1)+' 路　',pairs,pairs.indexOf(s),show));
    const ctrl=bar();
    function preset(a){a.forEach((x,i)=>menus[i].value=pairs.indexOf(x));show()}
    button(ctrl,'只靠绿册',()=>preset(['03','13','03','03']));
    button(ctrl,'试四个 03',()=>preset(Array(4).fill('03')));
    const out=result(),grid=add(v('div','comparison')),foot=line('');
    const hint=add(v('details','note')),content=v('p');hint.append(v('summary','','查看这张订单的基本册候选'),content);
    function show(){
       const order=menus.map(x=>pairs[x.value]);
       grid.replaceChildren();
       const valid=lists.map(xs=>xs.filter(p=>fits(p,order)).sort((a,b)=>area(a)-area(b)||Number(a)-Number(b)));
       const chosen=valid.map(a=>a[0]),bills=chosen.map(area),low=Math.min(...bills);
       chosen.forEach((x,i)=>badge(grid,i?'第 '+i+' 个价格点':'基本册',x+'　面积 '+toMoney(bills[i])+'\n可选 '+valid[i].length+' 套',bills[i]===low));
       out.dataset.winners=chosen.join(',');
       out.dataset.count=valid[0].length;
       const a=valid[0].filter(t=>!t.includes('3')),b=valid[0].filter(t=>t.includes('3'));
       out.textContent='蓝册能接 '+a.length+' 套，绿册能接 '+b.length+' 套。\n四本各自只备 35 套，各自都能接全部 1 296 张订单。';
       foot.textContent='本单最低 '+toMoney(low)+' 平方微米。单看一张订单，不能替代全库最高面积和总和。';
       content.textContent='蓝册　'+(a.join('、')||'无')+'。绿册　'+(b.join('、')||'无')+'。';
    }
    show();
 });
}
