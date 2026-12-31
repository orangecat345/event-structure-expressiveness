"""Re-use the immutable R04/R06 mapped design and four SDFs on the local lab VM.
An explicit 'new' action always creates a fresh remote directory under BD_EDA_ROOT.
No PDK, standard-cell code or license data is transferred. No sudo.
"""
from pathlib import Path
import os,io,re,json,sys,tarfile,subprocess,hashlib,shlex,argparse
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent))
import readings as R
from meter import need
ORIG={'pin':'r04','fifo':'r06','match':'r04','matrix':'r04','tiles':'r04','front':'r04','back':'r06','blind':'r04'}
JOBS={'pin':['late1','pulse1','gap1','focus1'],'fifo':['skew1','focus1'],
      'match':['match1','width1','data1','joint1','focus1'],'matrix':['grid1','focus1'],'tiles':['gridA','gridB','focus1'],'front':['focus1'],'back':['focus1'],'blind':['new1','focus1']}
VM=os.environ.get('BD_EDA_ROOT','')
def check_root():
    need(re.fullmatch(r'(?:/[A-Za-z0-9_][A-Za-z0-9_-]*)+',VM),
         'Set BD_EDA_ROOT to a trusted absolute directory for a private VM run.')
SSH=['ssh','-T','-o','BatchMode=yes','-o','ConnectTimeout=12','-o','StrictHostKeyChecking=yes',
    '-o','ServerAliveInterval=30',os.getenv('BD_EDA_HOST','')]
def ssh(cmd,data=None,stream=False):
    need(re.fullmatch(r'[a-zA-Z0-9_][a-zA-Z0-9_.@-]*',SSH[-1]),'Supply a trusted BD_EDA_HOST to run a VM command.')
    p=subprocess.run(SSH+[cmd],input=data,stdout=None if stream else subprocess.PIPE,check=True)
    return p.stdout
def digest(b):return hashlib.sha256(b).hexdigest()
def manifest(files):
    return ''.join(f"{digest(b)}  {f}\n"for f,b in sorted(files.items())).encode()
def inputs(kind):
    check_root()
    r=ORIG[kind]
    old=R.ROOT.parent/r
    src=R.ROOT.parent.parent/'build'/r
    vm=(old/'guest.txt').read_text().strip()
    need(re.fullmatch(VM+'/wm2_loop_[a-zA-Z0-9]+',vm))
    h=dict((f,t)for t,f in (s.split('  ',1)for s in (old/'input.sha256').read_text().splitlines()))
    fresh=dict((f,t)for t,f in (s.split('  ',1)for s in (old/'guest.sha256').read_text().splitlines()))
    files={}
    for f in (src/'rtl.f').read_text().split()+['rtl.f']:
        need(re.fullmatch('[A-Za-z0-9_.]+',f))
        b=(src/f).read_bytes()
        need(digest(b)==h[f],f)
        files[f]=b
    for f in ['mapped.v']+[c+'/corner.sdf'for c in R.CORNERS]:
        b=(old/f).read_bytes()
        need(digest(b)==fresh[f],f)
        files[f]=b
    files['prior.sv']=files.pop('driver.sv')
    # Keep the monitor, tx procedure, nominal, example and scan branches unchanged.
    addition=(BASE/(('matrix'if kind=='tiles'else kind)+'.steps.sv')).read_bytes()
    if kind=='tiles':
        addition=addition.replace(b'$test$plusargs("grid1")',b'($test$plusargs("gridA") || $test$plusargs("gridB"))')
        addition=addition.replace(b'           if(go) for',b'           if(($test$plusargs("gridA") && mw>=5) || ($test$plusargs("gridB") && mw<5)) go=0;\n           if(go) for')
    key=b'   end else if($test$plusargs("example"))' if kind not in ('fifo','back') else b'    end else if($test$plusargs("example"))'
    need(files['prior.sv'].count(key)==1)
    driver=files['prior.sv'].replace(key,addition+key)
    trial=(BASE/'trial.sh').read_bytes()
    if kind=='tiles':
        trial=trial.replace(b'pin) Jobs="late1 pulse1 gap1 focus1"',b'tiles) Jobs="gridA gridB focus1"')
    if kind=='matrix':
        trial=trial.replace(b'pin) Jobs="late1 pulse1 gap1 focus1"',b'matrix) Jobs="grid1 focus1"')
    if kind=='match':
        trial=trial.replace(b'pin) Jobs="late1 pulse1 gap1 focus1"',b'match) Jobs="match1 width1 data1 joint1 focus1"')
        trial=trial.replace(b'    ./simv "+$j"',b'    ./simv "+$j" "+profile=$(basename "$PWD")"')
    send={'trial.sh':trial,'kind':(kind+'\n').encode(),
        'ncolumns':str(len(json.loads((old/'map.json').read_bytes()))).encode(),
        'driver.sv':driver,'snapshot.sha256':manifest(files)}
    if kind=='blind':
        trial=trial.replace(b'pin) Jobs="late1 pulse1 gap1 focus1"',b'blind) Jobs="new1 focus1"')
        send['trial.sh']=trial
        for n in ('planned.mem','sealed.json'):
            send[n]=(BASE/'evidence'/n).read_bytes()
        need(digest(send['planned.mem'])==json.loads(send['sealed.json'])['memory'])
    if kind in ('front','back'):
        # Passive observation only. RTL uses the original top; gate replay
        # duplicates 17 read-only digital nets in the top-level VCD.
        core='dut.core_0.'
        gate='U1.'if kind=='front'else'U2.'
        names=['i_drive0','i_drive1','i_data0_1','i_data1_1','i_freeNext','w_firstTrig','w_secondTrig',
            'w_firstReq','w_secondReq','w_drive0Next','w_drive1Next']+[gate+s for s in ('A1','A2','B','C','Z')]+['o_driveNext']
        probe=(' wire [16:0] wmprobe = {'+', '.join(core+s for s in names)+'};\n').encode()
        token=b' initial begin'
        need(files['top.sv'].count(token)==1)
        send['scope.sv']=files['top.sv'].replace(token,probe+token)
        trial=trial.replace(b'pin) Jobs="late1 pulse1 gap1 focus1"',kind.encode()+b') Jobs="focus1"')
        trial=trial.replace(b'    ./simv "+$j"',b'    ./simv "+$j" "+profile=$(basename "$PWD")"')
        trial=trial.replace(b'../driver.sv ../top.sv ../mapped.v',b'../driver.sv ../scope.sv ../mapped.v')
        send['trial.sh']=trial
    send['sent.sha256']=manifest(send)
    return vm,files,send
def remote(folder):
    check_root()
    s=(folder/'guest.txt').read_text().strip()
    need(re.fullmatch(VM+'/wm2_dense_[a-zA-Z0-9]+',s))
    return s
def fresh(kind,folder):
    old,files,send=inputs(kind)
    folder.mkdir(exist_ok=False,parents=True)
    s=ssh('umask 077; mktemp -d '+VM+'/wm2_dense_XXXXXXXX').decode().strip().splitlines()[-1]
    (folder/'guest.txt').write_bytes((s+'\n').encode())
    need(remote(folder)==s)
    (folder/'kind').write_bytes(send['kind'])
    buf=io.BytesIO()
    with tarfile.open(fileobj=buf,mode='w:gz')as a:
        for f,b in send.items():
            h=tarfile.TarInfo(f);h.size=len(b);h.mode=0o600;h.mtime=1735689600
            a.addfile(h,io.BytesIO(b))
    cmd=['set -eu','umask 077','builtin cd '+s,'tar xzf -','mkdir '+' '.join(R.CORNERS)]
    for f in files:
        cmd.append('cp -- '+old+'/'+('driver.sv'if f=='prior.sv'else f)+' '+f)
    cmd.extend(['sha256sum -c snapshot.sha256','sha256sum -c sent.sha256'])
    ssh('\n'.join(cmd),buf.getvalue())
    for f,b in send.items():
        if f in ('snapshot.sha256','sent.sha256','ncolumns'):(folder/f).write_bytes(b)
    print('checked',kind,s,len(files),'archived inputs',flush=True)
    ssh('builtin cd '+s+" && (set -o pipefail; bash ./trial.sh 2>&1 | tee progress.txt; r=$?; echo $r >status.txt; exit $r)",stream=True)
def selection(kind):
    common=['kind','ncolumns','sent.sha256','snapshot.sha256','progress.txt','status.txt','sent.rpt','snapshot.rpt']
    for c in ['rtl']+R.CORNERS:
        suffixes=['nominal.log','nominal.vcd','exits.rpt','results.sha256','wave.vcd']
        suffixes+=[s+'.log'for s in JOBS[kind]]
        suffixes+=['compile.log'] if c=='rtl'else['annotate.log','sdfAnnotateInfo']
        common.extend([c+'/'+f for f in suffixes])
    return common
def fetch(folder):
    kind=(folder/'kind').read_text().strip()
    g=remote(folder)
    paths=selection(kind)
    raw=ssh('builtin cd '+g+' && test "$(cat status.txt)" = 0 && sha256sum -- '+' '.join(paths)+' > dense.sha256 && tar czf - -- dense.sha256 '+' '.join(paths))
    with tarfile.open(fileobj=io.BytesIO(raw),mode='r:gz')as f:
        need(sorted(f.getnames())==sorted(paths+['dense.sha256']))
        h=f.extractfile('dense.sha256').read()
        hashes={n:d for d,n in (s.split('  ',1)for s in h.decode().splitlines())}
        need(set(hashes)==set(paths))
        for n in paths:
            b=f.extractfile(n).read()
            need(digest(b)==hashes[n])
            dst=folder/n
            dst.parent.mkdir(exist_ok=True)
            if dst.exists():need(dst.read_bytes()==b,n)
            else:dst.write_bytes(b)
        (folder/'dense.sha256').write_bytes(h)
    print('checked return',len(paths),'files',len(raw),'compressed bytes',flush=True)
def note(folder,filepath):
    g=remote(folder)
    need(re.fullmatch(r'[0-9]+_[A-Za-z0-9_]+\.md',filepath.name))
    content=filepath.read_bytes()
    z=ssh('builtin cd '+g+' && ( set -C; cat > '+filepath.name+' ) && sha256sum '+filepath.name,content)
    need(z.decode().split()[0]==digest(content))
    print('checked note',filepath.name)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=('new','fetch','status','note'))
    p.add_argument('kind',choices=ORIG)
    p.add_argument('label')
    p.add_argument('--file',type=Path)
    a=p.parse_args()
    need(re.fullmatch(r'[a-zA-Z0-9_]+',a.label))
    folder=BASE/'local'/(a.kind+'_'+a.label)
    if a.action=='new':
        fresh(a.kind,folder)
        fetch(folder)
    else:
        need((folder/'kind').read_text().strip()==a.kind)
        if a.action=='fetch':fetch(folder)
        if a.action=='status':
            ssh('builtin cd '+remote(folder)+' && tail -12 progress.txt',stream=True)
        if a.action=='note':note(folder,a.file)
