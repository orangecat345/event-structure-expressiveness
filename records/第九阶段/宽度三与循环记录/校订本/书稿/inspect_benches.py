"""补课区第一组八个实验。实际点击，遍历灯数、宽度和归档时差，检查小屏。"""
from catalog import TMP,SRC
from verify_supplement import price
import json
def benches(page,goto,viewport,errs):
    assert page.locator('.bench').count()==36
    def bench(key):
        goto('do-'+key)
        node=page.locator('#do-'+key)
        node.locator('.again').click()
        return node
    def press(name):
        b.get_by_role('button',name=name,exact=True).click()
    def match(s):
        a=b.locator('.result').inner_text()
        assert s in a,(s,a)
    def shot(s):b.screenshot(path=TMP/(s+'.png'),animations='disabled')
    b=bench('jtable')
    for act in ['甲写d','乙写c','乙写b']:press(act)
    match('0 → 5 → 6 → 7')
    assert b.locator('.lit').count()==3
    press('记下这条路，重新走')
    for act in ['乙写c','甲写d','乙写b']:press(act)
    match('0 → 1 → 6 → 7')
    assert '甲d、乙c、乙b' in b.inner_text()
    shot('web-jtable')
    b=bench('jswap')
    match('已走 12 步　当前码 1750')
    for name,end in [('Y7 先还',1471),('Z7 先还',979)]:
        press(name);match('末码 '+str(end))
    match('已找到 2 / 2')
    press('退一步');match('已走 15 步')
    press('复位');match('已走 0 步');match('已找到 2 / 2')
    press('走到 1750')
    for k in [1,0,0,1]:b.locator('button.advance').nth(k).click()
    match('末码 979')
    b=bench('jlight')
    press('留 240');match('还剩 0 码');match('第 3 档')
    press('留 241');match('还差 1 码');match('第 4 档')
    b.locator('input[type=number]').fill('-1');match('整数')
    press('留 0')
    rows=b.evaluate(r"""b=>{
      const masks=Array.from(b.querySelectorAll('input[type=checkbox]')),w=b.querySelector('select'),out=b.querySelector('.result');
      const a=[];
      for(let i=0;i<512;i++) {
        masks.forEach((m,j)=>m.checked=(i>>j)&1);
        for(let j=0;j<8;j++){
          w.value=j;w.dispatchEvent(new Event('change'));
          a.push(Number(out.textContent.split('最低价 ')[1].split(' 码')[0].replace(/ /g,'')));
        }
      }
      return a;
    }""")
    assert rows==[val for mask in range(512) for val in price(((mask>>i)&7).bit_count() for i in (0,3,6))[1]]
    press('重来');press('122');match('158 099');shot('web-jlight');press('123');match('163 792')
    b=bench('jtapes')
    for name,end in [('全到 16 再读完',53695),('X 先收尾',71399),('Y 先收尾',54049),('Z 先收尾',53702),('X 收尾后，Y 直接读完',71788)]:
        press(name);match('已走 60 步　末码 '+str(end))
    match('已找到 5 / 5');shot('web-jtapes')
    b.locator('summary').click();assert '60　Z4　71788' in b.locator('.steplog').inner_text()
    press('退一步');match('已走 59 步');b.locator('.advance').nth(2).click();match('末码 71788')
    b=bench('jpairs')
    match('要列 1 对');press('CAB　1');match('要列 2 对')
    press('ACB　1');match('要列 0 对')
    b=bench('jrelay')
    for s,h in [('先翻再退','乙'),('先退再翻','甲')]:
        press(s);match(h+'夹牢')
        for _ in range(3):b.locator('.cards button').nth(1).click()
        match('最终　'+h+'夹牢');press('退一步');match('现在')
    for n,j in [(0,3),(1,9)]:b.locator('select').nth(n).select_option(index=j)
    match('固定清单要 2800 对')
    for i in range(5):b.locator('.cards button').nth(i).click()
    match('戊暂夹');shot('web-jrelay')
    b=bench('jrare')
    from itertools import product
    import lzma
    targets=json.loads(lzma.decompress((SRC/'seven.json.xz').read_bytes()))
    def paths(node):
        if type(node)==int:
            yield [],node
        else:
            for i,k in enumerate(node[1:]):
                for p,t in paths(k):yield [i]+p,t
    for k,key in enumerate(('three','window')):
        b.locator('select').select_option(index=k)
        for path,want in paths(targets[key]['strategy']):
            got=b.evaluate("""(e,path)=>{const buttons=e.querySelectorAll('.inside button');
              buttons[3].click();
              for(const i of path)buttons[i].click();
              const d=e.querySelector('details');
              return [d.hidden,d.dataset.result,d.querySelector('.steplog').textContent.split('\\n').length];
            }""",path)
            assert got==[False,str(want),67 if k==0 else 63],(path,want,got)
        press('换条路')
        for _ in range(7):press('下一步选较长的路')
        match('只用 7 问')
        press('退回一问');match('最多还问 1 对')
        press('下一步选较长的路')
    b.locator('summary').click()
    shot('web-jrare')
    b=bench('jtime')
    for x,res in [(375,'单次通过'),(400,'待判'),(500,'重复取数'),(525,'待判'),(600,'单次通过')]:
        press(str(x));match(res)
    press('500');match('扫点 723')
    assert b.locator('.pulse').count()==4
    shot('web-jtime')
    rows=b.evaluate("""b=>{
      const [c,t]=b.querySelectorAll('select'),s=b.querySelector('input'),out=b.querySelector('.result');
      let a=[];
      for(const i of [0,1,2,3])for(const j of [0,1,2]){
        c.value=i;t.value=j;
        for(let v=-4000;v<=4000;v+=25){
          s.value=v;s.dispatchEvent(new Event('input'));
          const f=out.textContent;
          a.push([parseInt(f.split(' ')[1],10),Number(f.split('时差 ')[1].split(' ')[0]),f.includes('待判')?'?':f.includes('重复取数')?'2':f.includes('单次通过')?'1':'-',b.querySelectorAll('.pulse').length]);
        }
      }
      return a;
    }""")
    actual=json.loads((SRC/'时差数据.json').read_text('utf8'))
    assert rows==[[row[0],row[1],row[-1],3+int(row[6]>=0)]for c in ['ssg_v0p81_-40c','ssg_v0p81_125c','ffg_v0p99_-40c','ffg_v0p99_125c']for v in ('raw','aset0d0','set0d0') for row in actual[c][v]]
    press('重来')
    for w in (375,320):
        viewport(w,812)
        for key in ('jtable','jswap','jlight','jtapes','jpairs','jrelay','jrare','jtime'):
            goto('do-'+key);b=page.locator('#do-'+key)
            if key=='jtime':press('500')
            if w==375:shot('phone-'+key)
            bad=b.evaluate("""e=>Array.from(e.querySelectorAll('button,label,.brow,.cards,.taperow,.result,.track,select')).filter(a=>a.getBoundingClientRect().right>innerWidth+1||a.scrollWidth>a.clientWidth+4&&a.clientWidth>0).map(a=>[a.className||a.tagName,a.innerText.slice(0,15),a.clientWidth,a.scrollWidth])""")
            assert not bad,(key,w,bad)
    viewport(1366,934)
    assert not errs,errs
    from inspect_timed import timed
    timed(page,goto,viewport,errs)
    from inspect_exchange import exchange
    exchange(page,goto,viewport,errs)
    from inspect_part import check as part
    part(page,goto,viewport,errs)
    print('Passed 8 research labs, 4096 prices, 3852 timing rows, two phone widths',flush=True)
