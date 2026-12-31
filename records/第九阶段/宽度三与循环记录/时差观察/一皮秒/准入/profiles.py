"""Generate the 16 Lean profiles and theorem statements from the fixed public
timing projection. The input cutoffs and falling path delays are checked equal.
No EDA tools. Integer times in ps, clipped to one cold two-pulse transaction.
"""
import json,hashlib,sys
from pathlib import Path
BASE=Path(__file__).resolve().parent
SRC=BASE.parent/'evidence'/'stages.json'
PROOF=BASE/'Profiles.lean'
def need(q,*args):
    if not q:raise AssertionError(args)
def stages():
    b=SRC.read_bytes()
    fix=json.loads((SRC.parent/'sealed.json').read_bytes())
    need(hashlib.sha256(b).hexdigest()==fix['files']['evidence/stages.json'])
    return json.loads(b)
def profile(p,e):
    a,b=p['wires'][e],p['wires'][1-e]
    need(a['minimum']==b['minimum'] and a['down']==b['down'])
    return tuple([a['up'],b['up'],a['down'],a['marker'],b['marker'],a['rise'],b['rise'],
          a['opening'],a['fall'],b['fall'],a['minimum'],p['minimum_high']])
def table():
    for k,parts in sorted(stages().items()):
        for c,p in enumerate(parts):
            for e in range(2):
                yield k,c,e,p,profile(p,e)
def bounds(values):
    a,s,d,m,k,r,u,o,f,g,w,h=values
    return (min(a+r,s+u)+h-d-min(f,g),d-s+f,a+r,s+u,k+r)
def make():
    lines=['import Contracts','',
      '/- Generated verbatim from the reviewed timing constants via profiles.py.',
      '   Only these specific path profiles are covered by the numerical bounds. -/',
      'open Admission','namespace Actual','variable {P J D : Int}','']
    names={'front':[],'back':[]}
    for k,c,e,p,v in table():
        pre=k[0]+str(c)+('I','J')[e]
        names[k].append(pre)
        w,b,r,s,f=bounds(v)
        lines.extend([f'def {pre} : Paths := ⟨'+', '.join(map(str,v))+'⟩',
           f'theorem fit_{pre} : Fit {pre} := by constructor <;> decide'])
        if k=='front':
            def args(x):
                t=p['capture'][x]
                return "("+str(t['setup'])+") ("+str(t['hold'])+")"
            su=max(t['setup'] for t in p['capture'])
            a,d=sorted([t['setup']for t in p['capture']])
            lines.extend([
              f'def test_{pre} (P J D : Int) :=',
              f'  allowed {pre} P J D {args(0)} ∧ allowed {pre} P J D {args(1)}',
              f'theorem use_{pre} (hj : 0 ≤ J) (hd : 0 ≤ D) :',
              f'    test_{pre} P J D ↔',
              f'    {w} ≤ P ∧ J < P + {b} ∧ D + {su} ≤ min (max {f} ({r}-J)) {s} := by',
              f'  unfold test_{pre}',
              f'  rw [allowed_iff {pre} fit_{pre} hj hd (by decide),',
              f'      allowed_iff {pre} fit_{pre} hj hd (by decide)]',
              f'  have x : base {pre} = {w} := by decide',
              f'  have y : gap {pre} = {b} := by decide',
              f'  have z : earliest {pre} J = min (max {f} ({r}-J)) {s} := by rfl',
              f'  rw [x,y,z]',
              '  omega',''])
        else:
            lines.extend([
              f'theorem use_{pre} (hj : 0 ≤ J) : safe {pre} P J ↔ {w} ≤ P ∧ J < P + {b} := by',
              f'  rw [safe_iff {pre} fit_{pre} hj]',
              f'  rfl',''])
    lines.extend(['def Closed (P J : Int) : Prop :=',
       '  '+' ∧\n  '.join(f'safe {n} P J'for n in names['back']),'',
       'def Pins (P J D : Int) : Prop :=',
       '  '+' ∧\n  '.join(f'test_{n} P J D'for n in names['front']),'',
       'theorem closed_iff (hj : 0 ≤ J) :',
       '    Closed P J ↔ 131 ≤ P ∧ J ≤ P+33 := by',
       '  unfold Closed',
       '  rw ['+',\n      '.join(f'use_{n} hj'for n in names['back'])+']',
       '  omega','',
       'theorem pins_iff (hj : 0 ≤ J) (hd : 0 ≤ D) :',
       '    Pins P J D ↔ 131 ≤ P ∧ J ≤ P+40 ∧ D ≤ max 79 (239-J) := by',
       '  unfold Pins',
       '  rw ['+',\n      '.join(f'use_{n} hj hd'for n in names['front'])+']',
       '  omega','',
       '/-- Pin platform admits one data change; closed platform has stable data.',
       '    Both quantify over all listed profiles and all independent widths. -/',
       'theorem both_iff (hj : 0 ≤ J) (hd : 0 ≤ D) :',
       '    (Pins P J D ∧ Closed P J) ↔ 131 ≤ P ∧ J ≤ P+33 ∧ D ≤ max 79 (239-J) := by',
       '  rw [closed_iff hj,pins_iff hj hd]',
       '  omega','',
       'theorem floor_example : Pins 131 164 79 ∧ Closed 131 164 := by',
       '  rw [both_iff (by decide) (by decide)]',
       '  decide','',
       'theorem failure_examples :',
       '    ¬ Closed 130 0 ∧ ¬ Closed 131 165 ∧ ¬ Pins 131 164 80 ∧ Pins 131 165 79 := by',
       '  rw [closed_iff (by decide),closed_iff (by decide),',
       '      pins_iff (by decide) (by decide),pins_iff (by decide) (by decide)]',
       '  decide','',
       *['#print axioms use_'+k for keys in names.values() for k in keys],
       '#print axioms closed_iff','#print axioms pins_iff','#print axioms both_iff',
       '#print axioms floor_example','#print axioms failure_examples','',
       'end Actual',''])
    return '\n'.join(lines).encode()
def run(write=False):
    b=make()
    if write:PROOF.write_bytes(b)
    need(PROOF.read_bytes()==b)
    return hashlib.sha256(b).hexdigest()
if __name__=='__main__':print(run('--write'in sys.argv))
