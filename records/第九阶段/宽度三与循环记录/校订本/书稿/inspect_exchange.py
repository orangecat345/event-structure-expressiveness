"""Offline reader exercise audit. Compare generated page outputs with
independent Python checks and original printed data, including edge cases.
"""
import os,json,random
from pathlib import Path
from fractions import Fraction
from itertools import combinations,product
from catalog import SRC,OUT,TMP
from verify_exchange import DATA,table

LABS=['mslip','mskew','mwidth','mtip','mgeneral','mbudget','mbox','mstar','mcommon']
def examples():
    rng=random.Random(912)
    tests=[];hist=[set(),set()]
    # Index rows by decoding each possible answer number independently.
    trit=lambda n:[n//3**j%3 for j in range(4)]
    low=[trit(m)for pos in range(4)for m in range(81)if 0 in trit(m)and trit(m).index(0)==pos]
    for late,how in enumerate([927,932]):
        for m in range(how):
            y=[rng.choice([52,81,82,130,131,145])for _ in range(4)]
            u=rng.randint(99,160)if late else rng.choice([0,rng.randint(1,98)])
            if m%3==1:y=[131]*4
            if not m:x=[1,52,132,131]
            elif not late:
                row,base=(trit(m-1),65)if m<=81 else (low[(m-82)%65],52+(m-82)//65)
                x=[[base,131,132][q]for q in row]
            else:
                pattern,base=(m-1,127)if m<=16 else ((m-17)%15,66+(m-17)//15)
                x=[132 if pattern>>i&1 else base for i in range(4)]
            tests.append([x,y,u,0,0]);hist[late].add(m)
    for i in range(800):
        t=[1,46,51,52,64,65,66,82,98,126,127,130,131,132,133,220]
        x=[rng.choice(t)for _ in range(4)];y=[rng.choice(t)for _ in range(4)]
        tests.append([x,y,rng.randint(0,160),rng.randint(0,160),rng.randint(0,245)])
    return tests,hist

def exchange(page,goto,viewport,errs):
    data=json.loads(DATA.read_bytes())
    def current(key):
        goto('do-'+key)
        b=page.locator('#do-'+key)
        b.locator('.again').click()
        return b
    def click(t):b.get_by_role('button',name=t,exact=True).click()
    def attr(a):return b.locator('.result').get_attribute('data-'+a)
    def shot(n):b.screenshot(path=TMP/(n+'.png'),animations='disabled')
    viewport(1366,934)
    b=current('mslip')
    assert attr('row')==''
    click('只留了标志')
    assert attr('row')=='5905'and'猜对了'in b.inner_text()
    shot('web-mslip')
    values=b.evaluate("""e=>{
      const [c,s]=e.querySelectorAll('select'),w=e.querySelector('input'),o=e.querySelector('.result');
      const check=Array.from(e.querySelectorAll('button')).find(b=>b.textContent==='只留了标志');
      let results=[];
      for(let i=0;i<4;i++)for(let j=0;j<2;j++)for(let k=1;k<=96;k++){
        c.value=i;s.value=j;w.value=k;w.oninput();check.click();
        results.push([+o.dataset.row,o.dataset.label,Array.from(e.querySelectorAll('.numeric')).map(a=>a.textContent),
            Array.from(e.querySelectorAll('.board span')).map(a=>a.textContent)]);
      }return results;
    }""")
    assert len(values)==768
    def wave(p):return f'[{p[0]}, {p[1]})'if p else '空'
    def flag(k):return '未写入'if k<0 else f'在 {k} 皮秒写入'
    for row,(n,label,items,flags)in zip(data['entry'],values,strict=True):
        c,k,w,m,t,l,h,a,j,p,q=row
        assert [m,t]==[n,label]and items[:2]==[wave(p),wave(q)]and flags==[flag(a),flag(j)]
        assert ('未收到通知'if t=='M'else wave([l,l+h]))in items[2]
    b=current('mskew')
    assert attr('labels')==''
    click('揭开中间一笔')
    assert attr('labels')=='1?1'
    shot('web-mskew')
    for i in range(8):
        b.locator('select').nth(0).select_option(str(i//2))
        b.locator('select').nth(1).select_option(str(i%2))
        assert attr('labels')==''
        click('只看两头，能保证吗')
        assert attr('labels')==('1?1'if not i else '111')
        content=b.inner_text()
        for _,_,_,n,t,L,W in data['tilt'][3*i:3*i+3]:
            assert f'第 {n} 笔'in content and f'{L} 到 {L+W}'in content
    b=current('mwidth')
    assert attr('min')=='183'and attr('menu')=='52,131|132,52'
    b.locator('select').select_option('1');assert attr('min')=='236'
    shot('web-mwidth')
    click('晚一格');assert attr('min')==''
    # Only the finite demonstration ranges are exercised here.
    jobs=[]
    for u,v in product((0,1,85,86,98,160,180,240),(0,85,87,160,180,240)):
        end=min(max(79,239-u),max(80,240-v))
        vals=[(x,y)for x in range(52,242)for y in range(52,242)
              if u<=x+33 and v<=y+34 and (x>=132 or y>=131 or u==0 and x==131 and y>=82)]
        for j,fn in enumerate([lambda x,y:x+y,lambda x,y:x+y*2,lambda x,y:2*x+y,lambda x,y:2*max(x,y)]):
            mincost=min(fn(x,y)for x,y in vals)
            jobs.append([u,v,end,j,str(mincost)]);jobs.append([u,v,end+1,j,''])
    values=b.evaluate("""(e,jobs)=>{
       let a=e.querySelectorAll('input'),z=e.querySelector('select'),o=e.querySelector('.result');
       return jobs.map(row=>{a.forEach((v,i)=>v.value=row[i]);z.value=row[3];z.onchange();return o.dataset.min})
    }""",jobs)
    assert values==[j[-1]for j in jobs]
    b=current('mtip')
    assert attr('code')=='0 0011001000'and attr('good')=='1'
    click('对调左一和左三');assert attr('good')=='0'
    click('试 U 大于 98');assert attr('good')=='1'
    shot('web-mtip')
    b.locator('input').first.fill('');assert attr('code')==''
    tests,hist=examples()
    values=b.evaluate("""(e,rows)=>{
        const a=e.querySelectorAll('input'),r=e.querySelector('.result');
        return rows.map(([x,y,u,v,d])=>{
          [...x,...y,u,v,d].forEach((t,i)=>a[i].value=t);a[0].oninput();
          return [r.dataset.code,+r.dataset.number,+r.dataset.good];
        });
    }""",tests)
    for i,((x,y,u,v,d),(code,m,ok))in enumerate(zip(tests,values,strict=True)):
        reference=d<=min(max(79,239-u),max(80,240-v)) and all(a>=52 and z>=52 and a+33>=u and z+34>=v and
                         (a>=132 or z>=131 or (a>=131 and u==0 and z>=82))for a,z in zip(x,y))
        assert int(reference)==ok and code==f'{int(u>98)} '+format(m,'010b')[::-1]
        if i<1859:
            assert m==(i if i<927 else i-927),(i,x,u,m)
            hist[int(u>98)].remove(m)
    assert hist==[set(),set()]
    b=current('mgeneral')
    for n in range(1,41):
        b.locator('input').evaluate('(a,x)=>{a.value=x;a.oninput()}',n)
        q=1+3**n+75*(2**n-1);p=1+2**n+76*(3**n-2**n)
        assert list(map(int,attr('numbers').split(',')))==[q,(q-1).bit_length(),p,(p-1).bit_length()]
    shot('web-mgeneral')
    b=current('mbudget');_,price,orders=table()
    for a,c in combinations(range(8),2):
        b.locator('select').first.select_option(str(a));b.locator('select').last.select_option(str(c))
        pair=[list(price)[a],list(price)[c]]
        rows=[(min(price[i]for i in xs),min(price[i]for i in xs if i in pair))for xs in orders.values()if set(pair)&set(xs)]
        assert int(attr('missed'))==168-len(rows)
        if len(rows)==168:
            assert max(Fraction(x,y)for y,x in rows)==Fraction(*map(int,attr('ratio').split(',')))
            assert max(x-y for y,x in rows)==int(attr('extra'))
    click('2 和 12');shot('web-mbudget')
    b=current('mbox')
    assert attr('count')=='7'and attr('missed')=='0'
    click('擦掉 31');assert '03,13'==attr('order')or int(attr('missed'))>=1
    shot('web-mbox')
    click('清空');assert attr('missed')=='36'
    click('按书上摆')
    for q in ('00','12','13','21','23','31','32'):
        button=f'行 {q[0]} 列 {q[1]}'
        click(button);assert int(attr('missed'))>0
        click(button);assert int(attr('missed'))==0
    b=current('mstar')
    click('只靠绿册');assert attr('winners').split(',')[0]=='3133'
    shot('web-mstar')
    pairs=sorted(data['orders'])
    star=[''.join(x)for x in product('0123',repeat=4)if '3'not in x and sum(map(int,x))%3==0 or x.count('3')==3 and '0'not in x]
    libs=[star]+[r[2]for r in data['frontier']]
    winners=b.evaluate("""e=>{
       const a=e.querySelectorAll('select'),r=e.querySelector('.result'),rows=[];
       for(let n=0;n<1296;n++){
          for(let i=0;i<4;i++)a[i].value=Math.floor(n/6**(3-i))%6;
          a[0].onchange();rows.push(r.dataset.winners);
       }return rows;
    }""")
    key=lambda plan:(sum([8064,8190,11466,12978][int(c)]for c in plan),plan)
    for order,result in zip(product(pairs,repeat=4),winners,strict=True):
        expect=[min((s for s in group if all(x in y for x,y in zip(s,order))),key=key)for group in libs]
        assert result==','.join(expect)
    b=current('mcommon')
    assert attr('missed')=='3'
    for i,j in product(range(4),repeat=2):
        z=b.get_by_role('button',name=f'行 {i} 列 {j}',exact=True)
        if not z.is_disabled():z.click();assert int(attr('missed'))>0
    click('揭开一种补法');assert attr('missed')=='0'
    click('只补一个');shot('web-mcommon')
    for w in [375,320]:
        viewport(w,825)
        for name in LABS:
            b=current(name)
            if name=='mslip':click('只留了标志')
            if name=='mskew':click('揭开中间一笔')
            if name=='mbudget':click('2 和 16')
            if name=='mgeneral':click('40 部')
            if w==375:shot('phone-'+name)
            bad=b.evaluate("""e=>Array.from(e.querySelectorAll('button,label,.brow,.result,.track,select,.board,.dotmatrix,.number,.wire,input')).filter(a=>a.getBoundingClientRect().right>innerWidth+1||a.scrollWidth>a.clientWidth+4&&a.clientWidth>0).map(a=>[a.className||a.tagName,a.innerText.slice(0,15),a.clientWidth,a.scrollWidth])""")
            assert not bad,(name,w,bad)
    viewport(1366,934);assert not errs,errs
    print('Passed 9 delivery labs, 792 archived cases, 384 menus, 1859 response codes plus 800 tests, 28 pairs, 1296 orders, 2 phone widths',flush=True)

if __name__=='__main__':
    from playwright.sync_api import sync_playwright
    with sync_playwright()as pw:
        exe=os.getenv('AES_BROWSER','C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe')
        br=pw.chromium.launch(headless=True,executable_path=exe if Path(exe).is_file()else None)
        try:
            page=br.new_page(locale='zh-CN',offline=True)
            page.set_default_timeout(4000)
            errs=[]
            page.on('pageerror',lambda e:errs.append(str(e)))
            page.goto((OUT/'分析事件结构·互动读本.html').as_uri())
            page.evaluate('document.fonts.ready');assert not errs,errs
            def goto(h):
                page.evaluate('h=>{location.hash=h}',h)
                page.wait_for_function('h=>document.getElementById(h).closest(".leaf").hidden===false',arg=h)
            def viewport(w,h):page.set_viewport_size(dict(width=w,height=h))
            exchange(page,goto,viewport,errs)
        finally:br.close()
