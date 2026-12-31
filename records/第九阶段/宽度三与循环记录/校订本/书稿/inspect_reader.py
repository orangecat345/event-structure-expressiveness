"""离线读本的宽屏、手机、操作与可访问性回归检查。浏览器使用临时上下文。"""
from pathlib import Path
from playwright.sync_api import sync_playwright
import json, os, sys, re
from catalog import *
from reader import LABS
HTML=OUT/'分析事件结构·互动读本.html'
def run(browser):
    print('Browser', browser.version,flush=True)
    ctx=browser.new_context(viewport={'width':1366,'height':934},locale='zh-CN',offline=True,accept_downloads=True)
    page=ctx.new_page();page.set_default_timeout(3500)
    errs=[];external=[]
    page.on('pageerror',lambda err:errs.append(str(err)))
    page.on('request',lambda req:external.append(req.url) if req.url.startswith(('https:','http:')) else None)
    page.goto(HTML.as_uri(),wait_until='load');page.evaluate('document.fonts.ready')
    def screen(name):page.screenshot(path=TMP/(name+'.png'),animations='disabled')
    def js(expr,v=None):return page.evaluate(expr,v)
    def goto(h):
        page.evaluate('h=>{location.hash=h}',h)
        page.wait_for_function('h=>document.getElementById(h).closest(".leaf").hidden===false',arg=h)
        page.wait_for_timeout(20)
    def test_lesson(n,cs=(),expected='',screenshot=None):
        goto('lab'+str(n));base='#lab'+str(n)
        def checker(*args):
            for op in args:
                if isinstance(op,int):page.locator(base+' .bodylab button').nth(op).click()
                else:
                    i,value=op
                    page.locator(base+' input[type=range]').nth(i).evaluate('(a,x)=>{a.value=x;a.dispatchEvent(new Event("input",{bubbles:true}))}',str(value))
        checker(*cs)
        report=page.locator(base+' .report').inner_text()
        assert expected in report,(n,expected,report)
        if screenshot:screen(screenshot)
        if '--smoke' not in sys.argv:
            page.locator(base+' [data-reset]').click()
        return report
    def viewport(width,height=820):page.set_viewport_size(dict(width=width,height=height))
    loc=page.locator
    print('Errors',errs,flush=True);assert not errs
    assert loc('.leaf:visible').count()==1 and loc('#cover').is_visible()
    assert loc('.leaf').count()==len(PAGES) and loc('.lab').count()==24
    assert loc('textarea').count()==loc('details.solve').count()==72
    assert loc('a.external').count()==18
    assert not js('()=>Array.from(document.querySelectorAll("a[href^=\\"#\\"]")).filter(a=>!document.getElementById(a.hash.slice(1))).map(a=>a.href)')
    assert not js('()=>Array.from(document.querySelectorAll("[id]")).filter(a=>document.getElementById(a.id)!==a).map(a=>a.id)')
    assert not js('()=>Array.from(document.querySelectorAll(".diagram")).filter(a=>!a.getAttribute("aria-label").replace("放大图，","")).length')
    from inspect_benches import benches
    if '--smoke' not in sys.argv:
        benches(page,goto,viewport,errs)
        if '--benches' in sys.argv:
            assert not external,external
            ctx.close()
            return
        goto('cover')
    screen('web-cover')
    loc('#cover .primary').click()
    loc('#p01').wait_for(state='visible')
    screen('web-first');loc('#p01 [data-labjump]').click()
    loc('#lab1 .bodylab button').first.wait_for(state='visible')
    assert '缺' in test_lesson(1,[2],'发水卡留在原地','web-lab1')
    if '--smoke' in sys.argv:
        viewport(375,812)
        for h in ['p01','lab1','lab14','check1','check20','lab17','phase','lab21','lab23','lab24','ex01','toc1','p15','index','end','cover']:
            goto(h);page.wait_for_timeout(80);screen('phone-'+h)
        page.wait_for_timeout(100);print('Final error list',errs,external);return
    test_lesson(1,[0,1,2,3,1,0,2],'两种经过')
    blind=test_lesson(1,[0,1,2,3,1,0,2,5],'没留星')
    assert blind.count('A B C')==2 and 'BAC' not in blind and 'ABC' not in blind
    starred=test_lesson(1,[5,6,0,1,2,3,1,0,2],'★ B')
    assert '★ A' in starred and starred.count('A B C')==2
    test_lesson(1,[5,6,0,1,2,5],'ABC')
    test_lesson(2,[0,2,3],'缺少猫贴纸')
    test_lesson(2,[0,1,3,4],'ABDE')
    test_lesson(3,[4],'分开了')
    test_lesson(3,[1,4],'看不见')
    test_lesson(4,[(0,10)],'3,628,800')
    test_lesson(5,[3,2,4,1],'叫错')
    test_lesson(6,[1,5],'AB 和 BA')
    test_lesson(6,[2,5],'能做')
    test_lesson(7,[1,3],'最少 2 种')
    test_lesson(8,[(0,50)],'合计都是 50')
    test_lesson(9,[0,1],'额外记忆是零位')
    test_lesson(10,[1,6,6],'全不撞色')
    for op,out in [(0,'W = 2'),(1,'都为 0'),(2,'都为 1')]:test_lesson(11,[op],out)
    loc('#lab11 .trycoding summary').click()
    loc('#lab11 [data-cell="b0"]').click()
    assert '这张表不能用' in loc('#lab11 .codedstate').inner_text()
    loc('#lab11 .trycoding .tools button').nth(1).click()
    assert '有 8 张' in loc('#lab11 .alltable').inner_text() and '有 0 张' in loc('#lab11 .alltable').inner_text()
    assert loc('#lab11 .alltable button').count()==8
    loc('#lab11 .alltable button').last.click()
    assert '都能正确作答' in loc('#lab11 .codedstate').inner_text()
    for a,w in [(7,'做不到'),(8,'W = 8'),(17,'W = 4'),(18,'W = 2'),(27,'W = 1')]:test_lesson(12,[(0,a)],w)
    test_lesson(13,[(0,50)],'5/8')
    test_lesson(14,[4,32],'5、8')
    assert loc('#lab14 .slot.em').count()==4
    test_lesson(15,[2,0,1],'都到 2')
    test_lesson(15,[2,1,0],'都到 2')
    test_lesson(15,[3,0,2],'2 和 3')
    test_lesson(16,[3,5],'你做到了')
    test_lesson(16,[1,3,5],'奇数')
    test_lesson(17,[0,1,3],'提交成功')
    test_lesson(17,[1,0,3],'还缺 c')
    test_lesson(18,[0,2],'右边查出')
    test_lesson(18,[1,0,2],'两边都接受')
    test_lesson(19,[0,1,0,1],'还有 37')
    test_lesson(19,[0,1,0,2,1],'O 有旧字')
    r=test_lesson(20,[0,1,2,0,1],'O 有旧字')
    t=test_lesson(20,[0,1,0,2,1],'O 有旧字')
    assert r.split('\n')[1:]==t.split('\n')[1:]
    test_lesson(21,[1,2],'还少 I')
    test_lesson(21,[1,0,2,2],'已经发布过')
    test_lesson(21,[0,1,2,3],'空闲')
    test_lesson(22,[2,3,2],'输入都是 10')
    for s,m in [(2,1),(3,2),(7,2),(8,1)]:test_lesson(23,[(2,s)],f'有 {m} 段通知')
    test_lesson(23,[(0,3),(1,5),(2,4)],'[5, 8) 和 [9, 12)')
    test_lesson(24,[(2,40)],'共 1 行')
    test_lesson(24,[(2,20)],'最小的是“交叉项”')
    print('Passed labs 1-24',flush=True)
    goto('p01')
    loc('#p01 [data-checkjump]').click();page.wait_for_url('**#check1')
    assert loc('#check1').is_visible()
    loc('#check1 [data-right="0"]').first.click()
    assert '再想一步' in loc('#check1 .explanation').inner_text()
    assert loc('#check1 .recap').first.is_visible()
    loc('#check1 [data-right="1"]').click()
    assert '答对了' in loc('#check1 .explanation').inner_text()
    assert '1/24 已答对' in loc('#learning summary').inner_text()
    page.reload();assert '1/24 已答对' in loc('#learning summary').inner_text()
    assert js("""()=>{
      for(const q of document.querySelectorAll('.quick')){
        const bad=q.querySelectorAll('[data-right="0"]'),good=q.querySelector('[data-right="1"]');
        if(bad.length!==2||!good)return false;
        bad.forEach(b=>b.click());
        if(!q.querySelector('.guess')||q.querySelector('.recap').hidden)return false;
        good.click();if(!q.querySelector('.correct')||!q.querySelector('.recap').hidden)return false;
        q.querySelector('.redo').click();
      }
      return true;
    }""")
    goto('p01')
    loc('#p01 .diagram').click();assert loc('#zoom').is_visible()
    page.keyboard.press('Escape');assert not loc('#zoom').is_visible()
    loc('#mark').click();assert loc('#mark').inner_text()=='已标记'
    loc('#p01 .jump a').nth(2).click();loc('#ex01').wait_for(state='visible')
    text='试写一行　BAC 能走。<练习>　✓'
    loc('[data-q="Q01-1"]').fill(text)
    loc('#ex01 details.solve').first.locator('summary').click()
    assert '缺 A' in loc('#ex01 details.solve').first.inner_text()
    page.reload();assert loc('[data-q="Q01-1"]').input_value()==text
    with page.expect_download() as info:loc('#ex01 [data-export]').click()
    download=info.value;assert text in download.path().read_text(encoding='utf-8-sig')
    goto('cover');assert '#ex01' in loc('#continue a').get_attribute('href')
    loc('#bookmarks summary').click();loc('#bookmarks a').click();loc('#p01').wait_for(state='visible')
    loc('#mark').click();assert loc('#mark').inner_text()=='书签'
    loc('#query').fill('第 '+str(serial('wmstates'))+' 页');loc('#query').press('Enter');loc('#wmstates').wait_for(state='visible')
    loc('#wmstates [data-labjump]').click();page.wait_for_url('**#lab21')
    loc('#query').fill('相位');assert loc('#hits a').count()>2
    loc('#query').fill('');goto('p01');page.keyboard.press('ArrowRight');loc('#start').wait_for(state='visible')
    print('Passed navigation, local answers, export and search',flush=True)
    for width in [1366,820,375,320]:
        viewport(width,840)
        if width==375:
            loc('#menu').click();loc('#sidebar').wait_for(state='visible')
            loc('[data-chapter="2"]').click();loc('#p02').wait_for(state='visible')
            assert not loc('#sidebar').is_visible()
        issues=js("""async () => {
          const bad=[];
          for (const p of pages) {
            location.hash=p.k;
            await new Promise(r=>requestAnimationFrame(r));
            const page=document.getElementById(p.k);
            if (page.hidden) await new Promise(r=>setTimeout(r,25));
            if(page.hidden||document.documentElement.scrollWidth>innerWidth+2||page.getBoundingClientRect().right>innerWidth+1)
              bad.push([p.k,document.documentElement.scrollWidth,innerWidth,page.hidden]);
          }
          return bad;
        }""")
        print('Width',width,'issues',issues[:8],flush=True);assert not issues
    assert not errs,errs
    assert not external,external
    ctx.close()
    locked=browser.new_context(offline=True)
    p=locked.new_page();p.add_init_script('Object.defineProperty(window,"localStorage",{get:()=>{throw Error("storage disabled")}})')
    p.goto(HTML.as_uri()+'#ex03');assert '未开放' in p.locator('#note3').inner_text() or '无法' in p.locator('#note3').inner_text()
    assert p.locator('#ex03').is_visible();locked.close()
    print('Offline reader passed',flush=True)
if __name__=='__main__':
    with sync_playwright() as p:
        exe=os.getenv('AES_BROWSER','C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe')
        if not Path(exe).is_file():exe=None
        browser=p.chromium.launch(executable_path=exe,headless=True)
        try:run(browser)
        finally:browser.close()
