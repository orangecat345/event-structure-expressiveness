/* 按书里约定的原子动作演算。所有计数本地完成。 */
{
 const data=%%partData%%;
 const options=['01','02','03','12','13','23'];
 const arr=n=>Array.from({length:n},(_,i)=>i);
 const label=(par,t,x,high=false)=>{
   const b=v('div','board'+(high?' best':''));
   b.append(v('b','',t),v('span','',x));par.append(b);return b;
 };
 const bit=x=>x?'1':'0';
 const names='ABCDEF';
 function code(a){
   const seen=bit(a.some(Boolean));
   return a.slice(1).map((x,i)=>bit(x!==a[i])).join('')+seen;
 }
 function groupControls({bar,button,show,n}){
   const row=bar(),a=arr(n).map(()=>false);
   let order=[];
   const keys=a.map((_,j)=>button(row,names[j],()=>{
     a[j]=!a[j];order=a[j]?[...order,j]:order.filter(i=>i!==j);paint();
   }));
   function paint(){
      keys.forEach((key,i)=>key.setAttribute('aria-pressed',a[i]));
      show(a,order.map(i=>names[i]).join('')||'空');
   }
   return paint;
 }
 panel('npress',({line,bar,button,choice,result,add})=>{
   line('先按两次 I，看看门卫和你意见相同吗。再把规则换成各来一次。');
   const rule=choice(bar(),'玩法　',['可以重复','各来一次'],0,reset);
   let done=[];
   const row=bar();
   const keys=['I','J'].map(k=>button(row,'交 '+k,()=>{done.push(k);paint()}));
   const back=button(row,'退一张',()=>{done.pop();paint()});
   const out=result(),r=add(v('div','comparison')),log=line('');
   function reset(){done=[];paint()}
   function paint(){
     keys.forEach((b,j)=>b.disabled=done.length>=8||(+rule.value===1&&done.includes('IJ'[j])));
     back.disabled=!done.length;
     const seen=new Set(),steps=[];let bad=0;
     done.forEach((t,i)=>{
       const before=seen.size;seen.add(t);
       const wish=before<2&&seen.size===2,rang=i%2===1;
       if(rang!==wish)bad++;
       steps.push((i+1)+'　'+t+'　'+(i%2)+' → '+(1-i%2)+'　'+(wish===rang?(wish?'正好响了':'不响，正确'):rang?'误响':'漏响'));
     });
     out.classList.toggle('warn',!!bad);out.dataset.code=[done.length%2,seen.size,bad].join(',');
     out.textContent=bad?'已经答错 '+bad+' 步。先检查第一处。':done.length?'到这里没有答错。'+(seen.size===2?'两人都来过了。':'还差一人。'):'先交一张票，纸片从 0 开始。';
     r.replaceChildren();label(r,'一格翻面',String(done.length%2));label(r,'每人写一格',bit(seen.has('I'))+bit(seen.has('J'))+'　'+(seen.size===2?'齐了':'没齐'));
     log.textContent=steps.join('\n')+(done.length>=8?'\n这张纸写满八步了。请退回或重来。':'');
   }
   paint();
 });
 panel('nthree',({line,bar,button,result,add})=>{
   line('点一个人表示到场，再点一次把他从这张照片里拿掉。试着让 A 和另外两人留下同一个码。');
   const paint=groupControls({bar,button,n:3,show(a,order){
     const q=code(a);
     r.replaceChildren();
     ['AB 翻','BC 翻','共同置一'].forEach((t,i)=>label(r,t,q[i],q[i]==='1'));
     const same=arr(8).map(i=>arr(3).map(j=>!!(i>>j&1))).filter(b=>code(b)===q).map(b=>[...'ABC'].filter((_,j)=>b[j]).join('')||'空');
     out.dataset.code=q;out.textContent='你选了 '+order+'　读到 '+q+'　'+(q==='001'?'全齐':'未齐')+'\n所有同码的场面　'+same.join(' 或 ');
     extra.textContent='再加一格 AC 翻面，会读到 '+bit(a[0]!==a[2])+'。看看它与前两格的关系。';
   }});
   const r=add(v('div','clockboard')),out=result(),extra=line('');paint();
 });
 panel('nsix',({line,bar,button,result,add,choice})=>{
   line('点亮几个名字，左边用三人组，右边用两人组。可以交换 C 与 D，再看读数有没有变。');
   const split=choice(bar(),'分法　',['ABC 和 DEF','ABD 和 CEF'],0,()=>paint());
   const paint=groupControls({bar,button,n:6,show(a,order){
      const ix=+split.value?[0,1,3,2,4,5]:arr(6);
      const b=ix.map(i=>a[i]),r3=[code(b.slice(0,3)),code(b.slice(3))],r2=[0,2,4].map(j=>code(b.slice(j,j+2)));
      cards.replaceChildren();
      label(cards,+split.value?'ABD　CEF':'ABC　DEF',r3.join('　')+'\n25 个码');label(cards,+split.value?'AB　DC　EF':'AB　CD　EF',r2.join('　')+'\n27 个码');
      out.dataset.code=[r3.join(''),r2.join('')].join(',');
      out.textContent='你选了 '+order+'。'+(a.every(Boolean)?'两种分法都齐了。':'两种分法都还没齐，缺 '+ix.filter(i=>!a[i]).map(i=>names[i]).join('、')+'。');
   }});
   const cards=add(v('div','comparison')),out=result();paint();
 });
 const best=[1];
 const rows=n=>arr(Math.min(n,3)).map(j=>({b:j+1,r:2**j,rest:best[n-j-1]}));
 for(let n=1;n<=24;n++)best.push(Math.min(...rows(n).map(t=>(t.r+1)*t.rest)));
 panel('ncount',({line,bar,button,result,add,choice})=>{
   const people=choice(bar(),'人数　',arr(24).map(i=>String(i+1)),5,show);
   const r=add(v('div','clockboard')),out=result();
   function show(){
     const n=1+(+people.value);r.replaceChildren();
     rows(n).forEach(({b,r:t,rest})=>{
       const k=(t+1)*rest;
       label(r,'先取 '+b+' 人',(t+1)+' × '+digit(rest)+'\n得 '+digit(k)+(best[n]===k?'　最省':''),best[n]===k);
     });
     const fresh=n<6?[1,2,3,7,14][n-1]:best[n];out.dataset.code=[best[n],fresh].join(',');
     out.textContent='留灯最低 '+digit(best[n])+' 码。若只响，最低 '+digit(fresh)+' 码。'+(n<6?'小人数另查第 288 页。':'从六人起两项相同。');
   }
   show();line('每格最多三人写。分完恰好剩零人时，余下的价格按 1 算。');
 });
 panel('ndata',({line,bar,button,result,add,choice})=>{
   line('先选“只有 I”，再改变 I 的数。只要两格和抽屉读数都一样，照片就相同。');
   const s=choice(bar(),'谁来了　',['空','只有 J','只有 I','两人都来'],1,show);
   const x=choice(bar(),'I 的数　',['0','1','2','3'],0,show);
   const out=result(),r=add(v('div','clockboard'));
   function show(){
      const i=+s.value;x.disabled=i<2;
      const word=code([i>=2,i===1||i===3]),d=i<2?0:+x.value;
      out.dataset.code=word+','+d;
      out.textContent='两格 '+word+'，抽屉 '+d+'。'+(word==='11'&&d===0?'只来 I 带 0、只来 J，照片一样。':word==='01'?'可取，取出 '+d+'。':'还不能取。');
      r.replaceChildren();
      ['00','11','01'].forEach((t,j)=>label(r,'控制 '+t,j?'可配 0、1、2、3':'只可配 0',word===t));
   }
   show();
 });
 const qs=[1,2,3,4,8,16,256];
 panel('nfour',({line,bar,button,result,add,choice})=>{
   line('先选六人，试一种、两种、四种、二百五十六种。注意绿色框和编号位数会不会一起变。');
   const row=bar(),people=choice(row,'人数　',arr(18).map(i=>String(i+1)),5,show),digits=choice(row,'纸条种数　',qs.map(String),3,show);
   const r=add(v('div','clockboard')),out=result();
   function show(){
     const n=1+(+people.value),q=qs[+digits.value],cost=rows(n).reverse().map(({b,r,rest})=>{
       const k=(1+r)*rest,f=r*rest;return {b,k,f,m:k+(q-1)*f};
     });
     const low=Math.min(...cost.map(t=>t.m));
     r.replaceChildren();cost.forEach(({b,k,f,m})=>label(r,'I 这组 '+b+' 人','K 为 '+digit(k)+'\nR 为 '+digit(f)+'\n共 '+digit(m)+' 种\n编号 '+Math.ceil(Math.log2(m))+' 位',m===low));
     out.dataset.code=cost.map(t=>t.m).join(',');
     out.textContent='取数前最少 '+digit(low)+' 种。'+(cost.filter(t=>t.m===low).length>1?'有并列第一。':'让 I 在 '+cost.find(t=>t.m===low).b+' 人组。')+'\n这几种构造都用 '+n+' 个局部控制格，另计数据。';
   }
   show();
 });
 panel('nfinish',({line,bar,button,result,add,choice})=>{
    line('用两路试一整轮。I 带 3，J 不带数。先后都行，灯亮才可取 F，取了才可归还 B。');
    const mode=choice(bar(),'数据保管　',['取走就清','归还才清'],0,()=>paint());
    let a=false,b=false,f=false,turn=1;
    const row=bar(),keys=['I','J','取 F','归还 B'].map((k,j)=>button(row,k,()=>{
      if(!j)a=true;if(j===1)b=true;if(j===2)f=true;
      if(j===3){a=b=f=false;turn++}
      paint();
    }));
    const r=add(v('div','comparison')),out=result(),t=line('');
    function paint(){
      keys.forEach((k,i)=>k.disabled=[a,b,!a||!b||f,!f][i]);
      const d=a&&(!f||+mode.value)?3:0,w=code([a,b]),ok=a&&b&&!f;
      r.replaceChildren();label(r,'两格与抽屉',w+'　数据 '+d);label(r,'已取记号',bit(f),f);
      out.dataset.code=[turn,w,d,bit(f),bit(ok)].join(',');
      out.textContent='第 '+turn+' 轮。'+(ok?'可以取出 3。':f?'已经取过，等待归还。':a?'等 J。':b?'等 I。':'从空桌开始。');
      t.textContent='两路四种字，取之前有 9 种。'+(+mode.value?'取后多 4 种，合计 13。':'取后多 1 种，合计 10。')+' 改选保管方式可以比较同一进度下的两个设计。';
    }
    paint();
 });

 const expand=[['00','11','22'],['01','12','20'],['02','10','21'],['33']];
 const four=[];
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)four.push(''+a+b+c+((9-a-b-c)%3+1));
 for(let j=0;j<4;j++)for(let x=1;x<3;x++){
   const w=[3,3,3,3];w[j]=x;w[3]=(w[3]+1)%4;four.push(w.join(''));
 }
 const matches=(word,order)=>[...word].every((ch,i)=>order[i].includes(ch));
 panel('nconstruct',({line,bar,button,choice,result})=>{
   line('名单里的两个数都可选。先把最后两份名单倒着查，然后照第 301 页的规则把四路卡展开。');
   const row=bar(),pick=[0,1,3,2,4].map((val,j)=>choice(row,'第'+(j+1)+'路　',options,val,show));
   const f=line(''),out=result(),after=line('');
   const key=bar();
   button(key,'试末两路 12 和 03',()=>{pick[3].value='3';pick[4].value='2';show()});
   button(key,'试五份 23',()=>{pick.forEach(a=>a.value='5');show()});
   function show(){
     const order=pick.map(k=>options[+k.value]),tail=order.slice(3);
     const allowed=expand.map(list=>list.filter(s=>matches(s,tail)));
     const last=arr(4).filter(j=>allowed[j].length);
     const short=order.slice(0,3).concat([last.slice(0,2).join('')]);
     const w=four.find(s=>matches(s,short)),replacement=allowed[+w[3]][0],long=w.slice(0,3)+replacement;
     f.textContent='末两路可用的替换　'+last.map(j=>allowed[j].join('、')+' 从 '+j+' 来').join('，')+'。\n先找这一单　'+short.join('　');
     out.dataset.code=[last.join(''),w,long].join(',');
     out.textContent='四路册子拿出 '+w+'，最后的 '+w[3]+' 换成 '+replacement+'。\n交出 '+long+'，五路都符合。';
     after.textContent=order.map((t,i)=>long[i]+' 在 '+t+' 里').join('，')+'。';
   }
   show();
 });
 panel('ncut',({line,bar,button,choice,result,add})=>{
   line('左列甲乙丙，右列丙丁。红行要有甲乙丙，蓝行要有丙丁。点一个字，把它从红行搬到蓝行，或搬回来。');
   const items=['甲','乙','丙','丙','丁'];
   let blue=[false,false,false,false,true];
   const r=add(v('div','comparison')),out=result();
   function show(){
      r.replaceChildren();
      for(let i=0;i<4;i++){
         const second=i%2,down=i>1,n=v('div','board');
         n.append(v('b','',(down?'蓝':'红')+'行'+(second?'右':'左')+'格'));
         const row=v('div','brow');n.append(row);r.append(n);
         for(let j=0;j<items.length;j++){
            if(blue[j]!==down||(j>=3)!==!!second)continue;
            const btn=button(row,items[j],()=>{blue[j]=!blue[j];show();r.querySelector('[data-position="'+j+'"]').focus({preventScroll:true})});
            btn.setAttribute('aria-label',(second?'右列':'左列')+items[j]+'移到'+(down?'红':'蓝')+'行');btn.dataset.position=j;
         }
         if(!row.childElementCount)row.append(v('span','','空'));
      }
      const red=items.filter((_,i)=>!blue[i]).join(''),low=items.filter((_,i)=>blue[i]).join('');
      const ok=red==='甲乙丙'&&low==='丙丁';
      out.dataset.code=[blue.map(bit).join(''),+ok].join(',');
      out.classList.toggle('warn',!ok);
      out.textContent='红行　'+(red||'空')+'。蓝行　'+(low||'空')+'。\n'+(ok?'对上了。再试把两个丙交换位置。':'还没对上。数数每行里的丙。');
   }
   show();
 });
 const cash=x=>(x/1000).toFixed(3);
 panel('ncost',({line,bar,button,result,add,choice})=>{
    line('每个上限配一份核过的 85 张库。你可以逐张检查面积。单位是平方微米。');
    const rows=data.prices;
    const row=bar(),cap=choice(row,'单套上限　',rows.map(item=>cash(item.peak)),8,()=>{index.value='0';paint()});
    const index=choice(row,'第几张　',arr(85).map(j=>String(j+1)),0,paint);
    const card=line(''),r=add(v('div','comparison')),out=result(),extra=line('');
    const key=bar();
    button(key,'找最贵的一张',()=>{const a=rows[+cap.value].deck.map(cost);index.value=String(a.indexOf(Math.max(...a)));paint()});
    button(key,'换下一张',()=>{index.value=String((+index.value+1)%85);paint()});
    function cost(w){return [...w].reduce((x,s)=>x+data.milli[+s],0)}
    function paint(){
       const k=+cap.value,p=rows[k],arr=p.deck.map(cost),j=+index.value,s=p.deck[j];
       const peak=Math.max(...arr),total=arr.reduce((x,y)=>x+y,0);
       card.textContent='卡 '+s+'　'+[...s].map(ch=>cash(data.milli[+ch])).join(' ＋ ')+' ＝ '+cash(arr[j]);
       r.replaceChildren();label(r,'最高一套',cash(peak),arr[j]===peak);label(r,'85 张合计',cash(total));
       out.dataset.code=[s,arr[j],peak,total].join(',');
       out.textContent='第 '+p.class+' 类。'+(k>=7?'与只用原九类相比，同上限总和少 '+cash((k===7?4250106:4250484)-total)+'。':'原来九类已有这个价格。');
       extra.textContent='本页只比较至少有一对位置占格不超过十二的 85 张库。没有算共享面积。';
    }
    paint();
 });
 panel('nswap',({line,bar,button,result,add,choice})=>{
   line('订单 01、01、23。让同桌只能看到这三份名单，交换前两路再看。');
   const row=bar(),list=['012','102','002','112','113','013','103','003'];
   const s=choice(row,'交给客户　',list,0,()=>{moved=false;paint()});
   let moved=false;
   const b=button(row,'交换前两路',()=>{moved=!moved;paint()});
   const cards=add(v('div','comparison')),out=result();
   function paint(){
      const w=list[+s.value],alt=w[1]+w[0]+w[2],answer=moved?alt:w,ok=answer===w;
      b.textContent=moved?'换回原位':'交换前两路';
      cards.replaceChildren();label(cards,'订单相同，照旧选',w);label(cards,'卡跟着换路',answer,ok&&moved);
      out.dataset.code=w+','+answer;out.classList.toggle('warn',!ok);
      out.textContent=!moved?'先按“交换前两路”，看看两张卡还一样吗。':ok?'两个答案相同。这次交换通过，仍要查其他订单。':'两个答案冲突。前两份名单没变，选择程序无法知道发生了交换。';
   }
   paint();
 });
 function strictBound(x,y,n){
    const a=BigInt(x)**BigInt(n),b=BigInt(y)**BigInt(n);
    return (a/b).toString(2).length;
 }
 panel('nxrate',({line,bar,button,result,add,choice})=>{
   line('两条严格下界都用整数乘方比较。检查第 108、109 和 110 份，差一位的现象会一直保持吗？');
   const row=bar(),n=choice(row,'份数　',arr(256).map(t=>String(t+1)),108,show);
   const jump=bar();[5,40,108,109,110].forEach(x=>button(jump,String(x),()=>{n.value=String(x-1);show()}));
   const r=add(v('div','comparison')),out=result(),d=line('');
   function show(){
     const k=1+(+n.value),a=strictBound(25627,10000,k),b=strictBound(256309246,100000000,k);
     r.replaceChildren();label(r,'用 2.5627','至少 '+a+' 位');label(r,'用 2.56309246','至少 '+b+' 位',b>a);
     out.dataset.code=[a,b].join(',');
     out.textContent=k+' 份。'+(b>a?'下界提高了 '+(b-a)+' 位。':'取整后，两条估计暂时相同。');
     d.textContent='逐份用三码再统一编号，有 '+(3n**BigInt(k)).toString(2).length+' 位就够。这两条下界只告诉你再少就不可能。';
   }
   show();
 });
}
