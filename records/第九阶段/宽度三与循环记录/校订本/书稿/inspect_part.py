"""读者视角检查第 25 至 36 个研究实验。浏览器断网，数据核对使用独立 Python 算式。"""
from catalog import TMP
from verify_part import LIST,DATA,bound,key,witness,prices,group,project
from itertools import product
from inspect_reader import HTML
import os, json

LABS=['npress','nthree','nsix','ncount','ndata','nfour','nfinish','nconstruct','ncut','ncost','nswap','nxrate']
def check(page,goto,viewport,errs):
    def go(name):
        goto('do-'+name);b=page.locator('#do-'+name)
        b.locator('.again').click()
        return b
    def code():return b.locator('.result').get_attribute('data-code')
    def click(t):b.get_by_role('button',name=t,exact=True).click()
    def snap(name):b.screenshot(path=TMP/('join-'+name+'.png'),animations='disabled')
    def select(i,j):b.locator('select').nth(i).select_option(index=j)
    def all_select(dims):
        return b.evaluate("""(e,ds)=>{
           const select=e.querySelectorAll('select'),out=e.querySelector('.result'),ans=[];
           function go(i){
              if(i===ds.length){select[i-1].onchange();ans.push(out.dataset.code);return;}
              if(select[i].length!==ds[i])throw Error('菜单长度');
              for(let j=0;j<ds[i];j++){select[i].selectedIndex=j;go(i+1)}
           }
           go(0);return ans;
        }""",dims)
    def walk(sizes):
        return b.evaluate("""(e,sizes)=>{
          const box=e.querySelector('.inside'),select=box.querySelector('select'),ans=[];
          const keys=Array.from(box.querySelectorAll('button'));
          for(let t=0;t<sizes;t++){
            if(select){select.selectedIndex=t;select.onchange()}
            let prev=0;for(let j=0;j<(1<<keys.length);j++){
              keys.forEach((k,i)=>{if(((prev^j)>>i)&1)k.click()});
              ans.push(box.querySelector('.result').dataset.code);prev=j;
            }
            keys.forEach(k=>k.click());
          }
          return ans;
        }""",sizes)
    viewport(1366,934)
    b=go('npress')
    click('交 I');click('交 I');click('交 J')
    assert code()=='1,2,2'and '误响'in b.inner_text()and'漏响'in b.inner_text()
    snap('npress');click('退一张');assert code()=='0,1,1'
    select(0,1);click('交 I');assert b.get_by_role('button',name='交 I').is_disabled()
    click('交 J');assert code()=='0,2,0'
    b=go('nthree')
    assert walk(1)==[key([(n>>i)&1 for i in range(3)])for n in range(8)]
    click('B');click('C');assert code()=='101' and 'A 或 BC' in b.inner_text()
    snap('nthree');click('A');assert code()=='001'
    b=go('nsix');rows=walk(2);assert len(rows)==128
    for (order,j),r in zip(product([[0,1,2,3,4,5],[0,1,3,2,4,5]],range(64)),rows,strict=True):
        a=[j>>i&1 for i in order]
        assert r==key(a[:3])+key(a[3:])+','+''.join(key(a[k:k+2])for k in (0,2,4))
    b=go('ncount')
    assert all_select([24])==[str(group(i))+','+str([0,1,2,3,7,14][i] if i<=5 else group(i))for i in range(1,25)]
    b=go('ndata')
    select(0,2);assert code()=='11,0'
    select(1,3);select(0,3);assert code()=='01,3'
    select(0,1);assert code()=='11,0'and b.locator('select').nth(1).is_disabled()
    b=go('nfour')
    assert code()=='85,81,75'
    snap('nfour')
    assert all_select([18,7])==[','.join(map(str,prices(n,q)))for n,q in product(range(1,19),[1,2,3,4,8,16,256])]
    b=go('nfinish');click('J');assert code()=='1,11,0,0,0'
    click('I');assert code()=='1,01,3,0,1'
    click('取 F');assert code()=='1,01,0,1,0'
    assert b.get_by_role('button',name='取 F').is_disabled()
    select(0,1);assert code()=='1,01,3,1,0'
    click('归还 B');assert code()=='2,00,0,0,0'
    click('I');click('J');click('取 F');assert code()=='2,01,3,1,0'
    b=go('nconstruct')
    click('试末两路 12 和 03');assert code().startswith('12,')
    snap('nconstruct')
    four,five=witness();got=set()
    for o,s in zip(product(LIST,repeat=5),all_select([6]*5),strict=True):
        suffix,f,g=s.split(',')
        assert suffix==project(*o[-2:]) and f in four and g in five and f[:3]==g[:3]and f[-1] in suffix[:2]
        assert all(x in t for x,t in zip(g,o,strict=True))
        got.add(g)
    assert got==five
    b=go('ncut');assert code()=='00001,0'
    click('左列丙移到蓝行');assert code()=='00101,1'
    click('左列丙移到红行');click('右列丙移到蓝行');assert code()=='00011,1'
    assert b.evaluate("""e=>{
      const out=e.querySelector('.result'),a=[];
      let prev=24;
      for(let j=0;j<32;j++){
        for(let t=0;t<5;t++)if(((prev^j)>>t)&1)e.querySelector('[data-position="'+t+'"]').click();
        if(out.dataset.code.endsWith(',1'))a.push(j);prev=j;
      }return a;
    }""")==[20,24]
    b=go('ncost');data=json.loads(DATA.read_bytes());click('找最贵的一张')
    assert code().endswith(',58464,58464,4245570')
    snap('ncost');click('换下一张')
    expected=[]
    for p in data['prices']:
        for w in p['deck']:
            bill=sum(data['milli'][int(i)] for i in w)
            expected.append(','.join(map(str,[w,bill,p['peak'],p['total']])))
    assert all_select([9,85])==expected
    b=go('nswap');click('交换前两路');assert code()=='012,102'
    select(0,4);click('交换前两路');assert code()=='113,113'
    b=go('nxrate');assert code()=='148,149'
    snap('nxrate')
    assert all_select([256])==[str(bound(i,25627,10000))+','+str(bound(i,256309246,10**8))for i in range(1,257)]
    for w in [375,320]:
        viewport(w,814)
        for k in LABS:
            b=go(k)
            if k=='npress':click('交 I');click('交 I')
            if k=='nfour':select(0,17);select(1,6)
            if w==375:snap('mobile-'+k)
            if k=='ncut':click('左列丙移到蓝行')
            bad=b.evaluate("""e=>[e,...e.querySelectorAll('button,label,select,.brow,.result,.board,.blurb')].filter(a=>a.getBoundingClientRect().right>innerWidth+1||a.clientWidth>0&&a.scrollWidth>a.clientWidth+3).map(a=>[a.className||a.tagName,a.innerText.slice(0,20),a.clientWidth,a.scrollWidth])""")
            assert not bad,(k,w,bad)
    viewport(1366,934)
    assert not errs,errs
    print('12 labs passed. 128 six-input photos, 126 menus, 7776 orders, 32 crossings, 765 costs, 256 bit bounds. Phones 375/320.',flush=True)
if __name__=='__main__':
    from playwright.sync_api import sync_playwright
    from pathlib import Path
    with sync_playwright()as p:
        exe=os.getenv('AES_BROWSER','C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe')
        browser=p.chromium.launch(executable_path=exe if Path(exe).is_file()else None,headless=True)
        ctx=browser.new_context(offline=True)
        page=ctx.new_page();errs=[];page.set_default_timeout(4000)
        page.on('pageerror',lambda e:errs.append(str(e)))
        page.on('request',lambda e:errs.append(e.url)if e.url.startswith(('https:','http:'))else None)
        page.goto(HTML.as_uri())
        def go(k):
            page.evaluate('k=>location.hash=k',k)
            page.wait_for_function('k=>!document.getElementById(k).closest(".leaf").hidden',arg=k)
        check(page,go,lambda w,h:page.set_viewport_size(dict(width=w,height=h)),errs)
        ctx.close();browser.close()
