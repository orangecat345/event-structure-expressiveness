"""Replay the public finite-controller experiments from the repository checkout."""
import argparse, subprocess
from pathlib import Path
import hashlib,json,re,sys,os
HERE=Path(__file__).resolve().parent
STAGE=HERE/'第九阶段'
SPECTRUM=STAGE/'事件结构谱分类'
LAB=SPECTRUM/'合成算术上同调'
ADAPT=SPECTRUM/'许可与并发/自适应'
CYCLE=LAB/'循环接口'

ORDER = [
    '.', '重数分界', '循环接口', '最优表', '对称性', '联合划分', '换份作用',
    '相位与反相', '列与共同归还', '多份循环', '方形与记录', '记录预算的渐近谱', '回程与记忆', '两码与截面', '两份两码', '分叉配对与上同调', '真实分叉', '配对读数', '三份两码', '多份奇偶', '五十二类与三轴', '最后一条保留轴', '全表与共同归还', '两种方向与奇圈', '九个提前登记点', '可见环境与复位', '任意阶障碍', '方向数与渐近谱', '借用与归还', '前驱与分数覆盖', '整数周期与乘积'
]

def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for part in iter(lambda: f.read(1048576), b''):
            h.update(part)
    return h.hexdigest()

def certificates(jobs):
    log = (LAB/'联合复核输出.md').read_text(encoding='utf-8-sig')
    stored = re.findall(r'^PASS FULL [0-9]+ files ([0-9a-f]{64})$', log, re.M)
    if len(stored) != 32 or len(jobs) != len(set(stored)):
        raise ValueError('expected 32 original certificate digests')
    for p, target in zip(jobs, stored):
        if sha(p/'verified.json') != target:
            raise ValueError('changed certificate ' + str(p))

def manifest():
    entries = (HERE/'SHA256SUMS').read_text(encoding='utf-8').splitlines()
    for line in entries:
        expected, name = line.split('  ', 1)
        p = (HERE/name).resolve()
        if HERE not in p.parents or sha(p) != expected:
            raise ValueError('changed public file ' + name)
    print('SHA256SUMS', len(entries), 'public files', flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='compile Lean and run the extended checks')
    parser.add_argument('--only', help='select cycle, base, adaptive, or an exact directory name')
    parser.add_argument('--list', action='store_true', help='list available suites')
    args = parser.parse_args()
    jobs = [LAB/p for p in ORDER] + [ADAPT]
    if args.list:
        print('\n'.join(p.name for p in jobs))
        return
    chosen = jobs
    if args.only:
        selected = {'cycle':CYCLE.name, 'base':LAB.name, 'adaptive':ADAPT.name}.get(args.only, args.only)
        chosen = [p for p in jobs if p.name == selected]
        if not chosen:
            parser.error('unknown suite, see --list')
    certificates(jobs)
    manifest()
    for p in chosen:
        print('RUN', p.name, flush=True)
        script = HERE/'cycle_snapshot.py' if p == CYCLE else p/'verify.py'
        cmd = [sys.executable, '-B', '-u', str(script)]
        if not args.full:
            cmd.append('--quick')
        env = {**os.environ, 'PYTHONUTF8':'1', 'PYTHONDONTWRITEBYTECODE':'1'}
        env.pop('PYTHONPATH', None)
        subprocess.run(cmd, cwd=p, env=env, check=True)
    certificates(jobs)
    manifest()
    print('PASS PUBLIC', 'FULL' if args.full else 'QUICK', len(chosen), 'suites',
          '(snapshot for cycle)' if CYCLE in chosen else '', flush=True)

if __name__ == '__main__':
    main()
