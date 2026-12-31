/* 检查四按钮 X 的所有两码表。固定起点 0，许可从每个可达记录反推。 */
function tryCoding(box){
  const extra=document.createElement('details');extra.className='trycoding';
  const title=document.createElement('summary');title.textContent='再试一步　亲手改换码表';extra.append(title);
  const add=(name,cl,txt,parent=extra)=>{
    const b=document.createElement(name);b.className=cl;b.textContent=txt;parent.append(b);return b;
  };
  add('p','','两码，换码人看不到卡。先改 b 行“旧 0”这一格，把它从 1 点成 0。看两个终点是否相同，再问别处会不会出错。');
  const alpha='abcd',words=['','b','d','da','dac','c','ca','cb','cab','cba'];
  const start=[0,0,1,1,1,1,1,1],f=[...start],cells=[];
  const t=add('div','tabedit','');
  for(const head of ['收到','旧 0','旧 1'])add('b','',head,t);
  for(const e of alpha){
    add('b','',e,t);
    for(let q=0;q<=1;q++){
      const i=cells.length;
      const b=add('button','',f[i],t);b.type='button';b.dataset.cell=e+q;
      b.onclick=()=>{f[i]^=1;report()};
      cells.push(b);
    }
  }
  function evaluate(x){
    const codes=new Map([['',0]]),seen=new Map();let witness=null;
    for(const w of words){
      if(w){
        const before=w.slice(0,-1),old=codes.get(before);
        codes.set(w,x[alpha.indexOf(w.at(-1))*2+old]);
      }
      for(const e of alpha){
        if(w.includes(e))continue;
        const extra=e==='c'?'':e==='d'?(w.includes('a')?'a 在':'a 不在'):Array.from(w).sort().join('');
        const q=codes.get(w),k=e+'/'+q+'/'+extra,ans=words.includes(w+e);
        if(!seen.has(k))seen.set(k,{w,ans});
        else if(seen.get(k).ans!==ans&&!witness)witness={x:seen.get(k).w||'空白',y:w||'空白',e,q,extra,ans};
      }
    }
    return {cab:codes.get('cab'),cba:codes.get('cba'),bad:witness};
  }
  const ans=add('div','codedstate','');ans.setAttribute('aria-live','polite');
  const actions=add('div','tools','');
  const undo=add('button','','恢复原表',actions),audit=add('button','','查遍 256 张表',actions);
  undo.type=audit.type='button';
  const whole=add('div','alltable','');whole.setAttribute('aria-live','polite');
  function report(){
    for(let i=0;i<8;i++){
      const b=cells[i];b.textContent=f[i];b.setAttribute('aria-label','按 '+alpha[i>>1]+'，旧码 '+(i%2)+'，新码 '+f[i]+'。点击翻转。');
      b.classList.toggle('changed',f[i]!==start[i]);b.setAttribute('aria-pressed',String(!!f[i]));
    }
    const r=evaluate(f),w=r.bad;
    ans.replaceChildren();
    add('div','trace','cab 留 '+r.cab+'　　cba 留 '+r.cba,ans);
    if(w)add('div','feedback attention','问 '+w.e+'。在“'+w.x+'”和“'+w.y+'”两处，它看见的都是码 '+w.q+(w.extra?'，而且都看到 '+w.extra:'')+'。正确答复却要先说“'+(w.ans?'不能':'能')+'”，再说“'+(w.ans?'能':'不能')+'”。这张表不能用。',ans);
    else add('div','feedback','十段经过里，每个没用过的按钮都能正确作答。试试保持许可全对，同时让两个终点合并。',ans);
  }
  undo.onclick=()=>{for(let i=0;i<8;i++)f[i]=start[i];whole.replaceChildren();report()};
  audit.onclick=()=>{
    const pass=[];let merge=0;
    for(let mask=0;mask<256;mask++){
      const y=Array.from({length:8},(_,i)=>(mask>>i)&1),r=evaluate(y);
      if(!r.bad){pass.push(y);if(r.cab===r.cba)merge++}
    }
    whole.replaceChildren();
    add('div','feedback','8 格各能填 0 或 1，共 256 张。能让所有许可答对的有 '+pass.length+' 张。其中让两个终点合并的有 '+merge+' 张。点下方表号，看看哪几格始终不动。',whole);
    const opts=add('div','tools','',whole);
    pass.forEach((v,i)=>{
      const b=add('button','','表 '+(i+1),opts);b.type='button';
      b.onclick=()=>{v.forEach((a,j)=>f[j]=a);report();t.scrollIntoView({block:'nearest'})};
    });
    add('div','labnote','检查方法是在每一处试问所有没用过的按钮。若同一个按钮看到的材料相同，它就得给出相同许可。起点固定为 0，交换码的名字不会改变结论。',whole);
  };
  report();box.append(extra);
}
