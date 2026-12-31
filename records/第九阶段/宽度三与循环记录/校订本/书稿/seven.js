/* Two independently audited trees. Create a legal full interleaving at each leaf. */
panel('jrare',({bar,choice,button,line,add,result})=>{
  const trees=%%trees%%;
  line('你来决定同事怎么回答。每选一次，下一问可能改变。试着让问题尽量早结束，再试一条最长的路。');
  const desk=bar(),mode=choice(desk,'实验 ',['两人，各三轮','三张二十格纸带'],0,reset);
  const here=line(''),prompt=add(v('div','qprompt'));
  const ctrl=bar(),pick=[0,1].map(k=>button(ctrl,'',()=>play(k)));
  const utils=bar(),undo=button(utils,'退回一问',()=>{answers.pop();show()});
  button(utils,'换条路',reset);
  const follow=button(utils,'下一步选较长的路',()=>play(height(current[1])>=height(current[2])?0:1));
  const out=result(),past=line(''),details=add(v('details'));
  const sum=v('summary','','展开一条符合回答的完整走法'),proof=v('div','steplog');
  details.append(sum,proof);
  line('问题只问一对具体格子。打印在纸上的数是动作编号，题中“第几格”从 1 开始数。所有分支都至少有一条真实走法。');
  let answers=[],current;
  const isRelay=()=>mode.value==='0',who=i=>(isRelay()?'甲乙':'XYZ')[i];
  function height(n){return typeof n==='number'?0:1+Math.max(height(n[1]),height(n[2]))}
  function item(i,k){
    return isRelay()?who(i)+'第'+(1+Math.floor((k-1)/12))+'轮'+['入场','翻面','退出'][(k-7)%12]+'（第'+k+'格）':who(i)+' 第 '+k+' 格';
  }
  function pair(row){const [i,a,j,b]=row;return [item(i,a),item(j,b)]}
  function play(k){answers.push(k);show()}
  function reset(){answers=[];show()}
  function example(branches){
    const h=[8,9,10,11,1,6,7,3,0,2,4,5],long=[...h,...h,...h.slice(0,8)];
    const tapes=isRelay()?[long,long]:machine[5].tapes;
    const w=tapes.map(()=>0),sig=tapes.map(()=>0);
    const trace=[],order=[];
    let s=machine[5].start,pin=-1;
    for(let n=0;n<tapes.reduce((v,t)=>v+t.length,0);n++){
      const i=tapes.findIndex((t,i)=>w[i]<t.length&&branches.every(([j,a,k,b])=>i!==k||w[i]+1!==b||w[j]>=a));
      if(i<0)throw Error('比较不相容');
      const k=++w[i],a=tapes[i][k-1];
      let step=(n+1)+'　'+who(i)+' 第'+k+'格　动作 '+a;
      order.push(who(i));
      if(isRelay()){
        const p=k%12;
        if(p===7){sig[i]=1;if(pin<0&&sig[1-i])pin=i}
        if(p===8)sig[i]=2;
        if(p===9){if(pin===i||(pin>=0&&sig[pin]===1))pin=-1;sig[i]=0}
        if([7,8,9].includes(p))step+='　'+(pin<0?'无夹子':who(pin)+(sig[pin]===1?'暂夹':'夹牢'));
      }else{s=machine[5].transitions[s][i][a];step+='　码 '+s}
      trace.push(step);
    }
    if((isRelay()?pin:s)!==current)throw Error('走法末码与结论不合');
    details.dataset.result=String(current);
    proof.textContent='每个字表示谁读一格\n'+order.join('')+'\n\n'+trace.join('\n');
  }
  function show(){
    current=trees[isRelay()?'three':'window'];
    const log=[],branches=[];
    for(const k of answers){
      const p=current[0],[a,b]=pair(p);
      log.push((log.length+1)+'　'+(k?b:a)+' 在 '+(k?a:b)+' 之前');
      branches.push(k?[p[2],p[3],p[0],p[1]]:p);
      current=current[1+k];
    }
    undo.disabled=!answers.length;
    const done=typeof current==='number';
    follow.disabled=done;details.hidden=!done;details.open=false;
    ctrl.hidden=done;ctrl.style.display=done?'none':'';
    here.textContent=isRelay()?'每张纸带 32 格。一次列完要问 21 对。这里要找最后谁夹牢。':'第 208 页的同一台机器。一次列完要问 12 对。这里要找最后的码。';
    past.textContent=log.join('\n');
    if(!done){
      const names=pair(current[0]);
      prompt.textContent='第 '+(1+answers.length)+' 问　哪一个先发生？';
      pick.forEach((btn,i)=>btn.textContent=names[i]+'先');
      out.textContent='已经问了 '+answers.length+' 对。照这张问题表走，最多还问 '+height(current)+' 对。';
    }else{
      prompt.textContent='可以停下了。';
      out.textContent='只用 '+answers.length+' 问就确定了。'+(isRelay()?'夹子在'+who(current)+'手里。':'整机末码是 '+current+'。')+'\n照你的回答排出一条走法，核对最后一步。';
      example(branches);
    }
  }
  reset();
});
