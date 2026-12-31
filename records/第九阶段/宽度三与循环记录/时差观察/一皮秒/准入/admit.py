"""Ask the abstract one-cold-transaction model about a WHOLE family of inputs.
Integer ps. Positive skew means I leads. A rejection includes a model witness.
Examples:
  python -B admit.py both --common 131 164 79
  python -B admit.py pins --directed 131 130 1 0 0
  python -B admit.py both --band 10 140 5 94
  python -B admit.py both --menu 85 85 154
The band input is width uncertainty, nominal skew radius, skew error, data cap.
Closed data are stable. D=0 also covers a change at zero on the pin platform.
"""
import argparse,json,sys
from functools import lru_cache
from itertools import product
from profiles import stages,need
import tilt as F
import entry as gate
profiles=lru_cache(None)(stages)
clocks=lru_cache(None)(gate.gates)
NOM=(292,233,122,121)
def report(side,c,wi,wj,s,d,reason):
    p=profiles()[side][c]
    h=gate.model(p,clocks()[side][c],wi,wj,s,0,0,d)
    need(h.label!='1',side,c,wi,wj,s,d,h)
    return dict(kind=reason,side=side,corner=c,corner_name=F.R.CORNERS[c],
          widths=[wi,wj],skew=s,change=d,data=[0,0],wave=h.wave,label=h.label)

def sides(mode):
    need(mode in ('pins','closed','both'))
    return ['front','back']if mode=='both'else['front'if mode=='pins'else'back']

def timing(sx,sy,u,v):
    j=min(u,160);k=min(v,160)
    t=F.latest(u,v)
    s=j if 239-j==t else -k
    return report('front',2,sx,sy,s,t+1,'data')

def directed(mode,x,y,u,v,d):
    need(min(u,v,d)>=0)
    floor,solo=(47,76)if mode=='pins'else(52,82)
    need(min(x,y)>0,'widths must be positive')
    branches=sides(mode)
    bounds=dict(widths=[x,y],skew=[-v,u],data=d if 'front'in branches else 'stable')
    r=dict(model=mode,bounds=bounds,
        marker_floor=floor,second_path_floor=solo,
        max_skew_if_widths_fit=[y+(41 if mode=='pins'else 34),x+(40 if mode=='pins'else 33)],
        data_cap_if_widths_and_skews_fit=F.latest(u,v) if 'front'in branches else None,accepted=False)
    if min(x,y)<floor:
        w=report(branches[-1],0,x,y,0,-1,'marker')
    elif not F.wide(x,y,u):
        w=report(branches[0],0,130,130,0,-1,'short')if x<=130 else report(branches[0],0,131,130,1,-1,'tie')
    elif x==131 and y<solo:
        w=report(branches[-1],0,x,y,0,-1,'short without second path')
    elif v>r['max_skew_if_widths_fit'][0] or u>r['max_skew_if_widths_fit'][1]:
        a,b=r['max_skew_if_widths_fit']
        s=b+1 if u>b else -a-1
        w=report(branches[-1],3 if mode=='pins'else 2,x,y,s,-1,'split')
    elif 'front'in branches and d>r['data_cap_if_widths_and_skews_fit']:w=timing(x,y,u,v)
    else:r['accepted']=True;return r
    need(w['widths'][0]>=x and w['widths'][1]>=y and -v<=w['skew']<=u and w['change']<=d)
    return dict(r,counterexample=w)

def common(mode,p,j,d):
    return directed(mode,p,p,j,j,d)

def band(mode,e,j,eta,d):
    need(min(e,j,eta,d)>=0)
    r=j+eta
    modes=sides(mode)
    a,b=(52,161)if mode=='pins'else(49,155)
    out=dict(model=mode,nominal_widths=NOM,width_radius=e,nominal_skew=j,jitter=eta,data=d if 'front'in modes else 'stable',
       checks=dict(max_e=a,max_radius_plus_e=b,max_change=max(79,239-r) if 'front'in modes else None),accepted=False)
    if e>a:
        w=NOM[3]-a-1
        z=report(modes[-1],3,w,w,0,-1,'short')
    elif e+r>b:
        c=3 if mode=='pins'else 2
        w=NOM[c]-e
        z=report(modes[-1],c,w,w,b+1-e,-1,'split')
    elif 'front'in modes and d>max(79,239-r):
        z=timing(NOM[2],NOM[2],r,r)
    else:out['accepted']=True;return out
    t=z['skew'];m=max(-j,min(j,t))
    z.update(nominal_skew=m,skew_error=t-m)
    need(max(abs(w-NOM[z['corner']])for w in z['widths'])<=e and abs(t-m)<=eta and z['change']<=d)
    return dict(out,counterexample=z)

def menu(mode,u,v,d):
    need(min(u,v,d)>=0)
    sides(mode)
    a,b,i,j=(47,76,40,41)if mode=='pins'else(52,82,33,34)
    if mode!='closed'and d>F.latest(u,v):
        return dict(feasible=False,reason='data',minima=[],latest=F.latest(u,v))
    x=max(a,u-i);y=max(a,v-j)
    choices={(x,max(131,y)),(max(x,132),y)}
    if not u:choices.add((max(x,131),max(y,b)))
    keep=sorted((r,t)for r,t in choices if not any(m<=r and n<=t and (m,n)!=(r,t)for m,n in choices))
    for r,t in keep:
        need(directed(mode,r,t,u,v,d)['accepted'])
        for m,n in [(r-1,t),(r,t-1)]:need(not directed(mode,m,n,u,v,d)['accepted'])
    return dict(feasible=True,skew=[-v,u],minima=keep,minimum_sum=min(r+t for r,t in keep),
        minimum_equal=max(131,x,y),latest=F.latest(u,v) if mode!='closed'else None)

def selftest():
    result={}
    for mode in ['pins','closed','both']:
        n=passed=0;closed=mode!='pins'
        for x,y in product([1,46,47,51,52,75,76,81,82,95,129,130,131,132,250,999],repeat=2):
            for u in [0,1,159,160,161,x+33,x+34,x+40,x+41,2000]:
                for v in [0,1,159,160,161,y+34,y+35,y+41,y+42,2000]:
                    cap=F.latest(u,v)
                    for d in [0,cap,cap+1]:
                        a=directed(mode,x,y,u,v,d)['accepted']
                        ok=gate.rule(mode,x,y,u,v,d)
                        need(a==ok)
                        passed+=a;n+=1
        for p,j,d in product([1,75,76,82,130,131,132,501],[0,1,159,160,164,165,171,172,611],[0,79,80,239,240]):
            a=common(mode,p,j,d)['accepted']
            need(a==(p>=131 and j<=p+(33 if closed else 40) and(mode=='closed'or d<=max(79,239-j))))
            passed+=a;n+=1
        for e,j,h,d in product([0,1,10,49,50,52,53,80,350],[0,1,103,155,156,160,161,162,2000],[0,3,25,160],[0,79,80,95,239]):
            a=band(mode,e,j,h,d)['accepted']
            need(a==(e<=(49 if closed else 52) and j+h+e<=(155 if closed else 161) and
                 (mode=='closed'or d<=max(79,239-j-h))))
            passed+=a;n+=1
        tested=0
        for u,v,d in product([0,1,85,87,100,159,160,161,179,10000],repeat=3):
            t=menu(mode,u,v,d)
            for x,y in product([1,47,52,75,76,82,130,131,132,150,180,10010],repeat=2):
                need(any(i<=x and j<=y for i,j in t['minima'])==gate.rule(mode,x,y,u,v,d))
                tested+=1
        result[mode]=dict(queries=n,accepted=passed,witnesses=n-passed,menu_points=tested)
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('mode',choices=['pins','closed','both','check'])
    g=p.add_mutually_exclusive_group()
    g.add_argument('--common',nargs=3,type=int,metavar=('P','J','D'))
    g.add_argument('--directed',nargs=5,type=int,metavar=('X','Y','U','V','D'))
    g.add_argument('--band',nargs=4,type=int,metavar=('E','J','ETA','D'))
    g.add_argument('--menu',nargs=3,type=int,metavar=('U','V','D'))
    a=p.parse_args()
    try:
        if a.mode=='check':out=selftest()
        elif a.common:out=common(a.mode,*a.common)
        elif a.directed:out=directed(a.mode,*a.directed)
        elif a.menu:out=menu(a.mode,*a.menu)
        elif a.band:out=band(a.mode,*a.band)
        else:p.error('choose --common, --directed --band or --menu')
    except AssertionError as exc:p.error(str(exc))
    print(json.dumps(out,indent=2))
