"""Play the seven additional timing lessons in the offline HTML."""
from catalog import SRC,TMP
import json
KEYS=['vtrack','vfour','vclock','vprice','vmatch','vdoor','vchoice']
def timed(page,goto,viewport,errs):
    data=json.loads((SRC/'时差复验.json').read_bytes())
    def bench(key):
        goto('do-'+key)
        e=page.locator('#do-'+key)
        e.locator('.again').click()
        return e
    def press(name):b.get_by_role('button',name=name,exact=True).click()
    def match(text):
        words=b.locator('.result').inner_text()
        assert text in words,(text,words)
    def shot(name):b.screenshot(path=TMP/(name+'.png'),animations='disabled')
    def get(attr):return b.locator('.result').get_attribute('data-'+attr)
    b=bench('vtrack')
    assert '旧表没有' in b.inner_text()
    press('我猜通过');match('再看记录')
    for t,res in [(375,'1'),(385,'1'),(386,'?'),(405,'?'),(406,'2'),(500,'2'),(600,'1')]:
        press(str(t));assert not get('label')
        press('直接揭开');assert get('label')==res
    press('386');press('我猜问号');match('猜对了');shot('web-vtrack')
    b=bench('vfour')
    for i,state in [(0,'乙、丙、丁'),(2,'乙、丁'),(3,'剩 丁')]:
        b.locator('select').select_option(index=i);press('提问');match(state)
    assert b.get_by_role('button',name='提问',exact=True).is_disabled()
    press('撤回一问');match('乙、丁');shot('web-vfour')
    b=bench('vclock')
    assert get('groups')=='1'
    press('603');match('乙丙还分不开');assert get('groups')=='2'
    press('604');assert get('groups')=='3'
    press('601');press('给出最终位');assert get('groups')=='2'
    press('603');assert get('groups')=='3'
    press('782');match('问号');assert '测试点　X' in b.inner_text()
    press('601');shot('web-vclock')
    b=bench('vprice')
    assert get('total')=='13,11,9'
    shot('web-vprice')
    costs=b.evaluate("""e=>{
        const [task,n]=e.querySelectorAll('select'),h=e.querySelector('input'),out=e.querySelector('.result'),a=[];
        for(let k=0;k<2;k++)for(let s=1;s<=24;s++){
          task.value=k;n.value=s-1;
          for(let t=0;t<=96;t++){
            h.value=t;h.oninput();
            a.push(out.dataset.total);
          }
        }
        return a;
    }""")
    assert costs==[','.join(str(b+(m**s-1).bit_length())for b,m in enumerate(row[2:]))
                   for task in ('fine','binary') for s in range(1,25)for row in data['turns'][task]for t in range(row[0],row[1]+1)]
    print('Passed all 4,656 advance-price menus',flush=True)
    b=bench('vmatch')
    match('205、61');assert get('labels')=='12'
    shot('web-vmatch')
    rows=b.evaluate("""e=>{
      const s=e.querySelector('input'),c=e.querySelector('select'),out=e.querySelector('.result'),a=[];
      for(let i=0;i<4;i++){
        c.value=i;
        for(let j=-750;j<=750;j++){
          s.value=j;s.oninput();
          a.push([JSON.parse(out.dataset.record),e.querySelectorAll('.pulse').length]);
        }
      }
      return a;
    }""")
    assert rows==[[r,2+(len(r[1])+len(r[3]))//2]for c in data['samples']for r in c]
    b=bench('vdoor')
    assert get('lows')=='0,44'
    press('156');match('问号');assert get('lows')=='0,43'
    shot('web-vdoor')
    lows=b.evaluate("""e=>{
      const s=e.querySelector('input'),out=e.querySelector('.result'),a=[];
      for(let j=140;j<=176;j++){s.value=j;s.oninput();a.push(out.dataset.lows)}
      return a;
    }""")
    assert lows==[','.join(str(r[k][2]-r[k][1]if len(r[k])==4 else 0)for k in(1,3))
                  for r in data['samples'][2][890:927]]
    b=bench('vchoice')
    match('19 008');match('set0d0')
    press('晚 72');match('11.466')
    assert '淘汰 set0d0' in b.inner_text()
    shot('web-vchoice')
    b.locator('select').first.select_option(index=2);match('没有')
    menus=b.evaluate("""e=>{
      const [g,p,d]=e.querySelectorAll('select'),out=e.querySelector('.result'),a=[];
      for(let i=0;i<3;i++) for(let j=0;j<p.options.length;j++) for(let k=0;k<d.options.length;k++){
        g.value=i;p.value=j;d.value=k;d.onchange();
        a.push([out.dataset.good,out.dataset.best,Number(out.dataset.n),e.querySelectorAll('.cardrow.best').length]);
      }
      return a;
    }""")
    m=data['choice'];expected=[]
    for k in ('both','pins','plus_replay'):
        for i,row in enumerate(m['tabs'][k]):
            for j,valid in enumerate(row):
                top=[s for s in valid if m['labels'][valid[0]][1]==m['labels'][s][1]]
                expected.append([','.join(map(str,valid)),','.join(map(str,top)),432*(10-i)*(j+1),len(top)])
    assert menus==expected
    for w in (375,320):
        viewport(w,812)
        for key in KEYS:
            b=bench(key)
            if key=='vtrack':press('直接揭开')
            if key=='vprice':b.locator('select').nth(1).select_option(index=23)
            if key=='vchoice':press('晚 72')
            if w==375:shot('phone-'+key)
            bad=b.evaluate("""e=>Array.from(e.querySelectorAll('button,label,.brow,.board,.cardrow,.result,.track,select,.long')).filter(a=>a.getBoundingClientRect().right>innerWidth+1||a.scrollWidth>a.clientWidth+4&&a.clientWidth>0).map(a=>[a.className||a.tagName,a.innerText.slice(0,16),a.clientWidth,a.scrollWidth])""")
            assert not bad,(w,key,bad)
    viewport(1366,934)
    assert not errs,errs
    print('Passed 7 new labs, 6,004 matched pairs, 37 cancellation cases and 750 menus, 2 phone widths',flush=True)
