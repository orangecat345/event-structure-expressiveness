"""Rebuild the finite results and compare with the archived evidence."""
from argparse import ArgumentParser
import csv
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

from common import HERE, digest, need, read_json
import derive
import emit
import refine


def manifest():
    for line in (HERE/'SHA256SUMS').read_text('utf8').splitlines():
        sha, k = line.split('  ', 1)
        p = (HERE/k).resolve()
        need(p.is_relative_to(HERE) and digest(p) == sha, k)


def rows(k):
    with (HERE/'results'/k).open(encoding='utf8', newline='') as f:
        return list(csv.DictReader(f))


def compare():
    core = {r['name']:r for r in rows('area.csv')}
    cases = read_json('model/cases.json')
    need(len(core) == 283 and set(core) == set(cases), 'area survey index')
    for k,r in core.items():
        need(r['sha256'] == cases[k]['sha256'], k)
    closed, stream = rows('r06.csv'), rows('r09.csv')
    corners = {f'{part}_{t}c' for part in ['ffg_v0p99','ssg_v0p81'] for t in [-40,125]}
    def select(table, k):
        group = [r for r in table if r['variant']==k and r['corner']!='rtl']
        need(len(group)==4 and {r['corner'] for r in group}==corners, k)
        return group
    def total(group, col):
        return sum(int(r[col]) for r in group)
    keys = read_json('results/key.json')
    for k,v in keys.items():
        a, b = select(closed, k), select(stream, k)
        need(total(a,'n')==6144 and total(b,'batches')==108, k)
        need(float(core[k]['area'])==v['area'], k)
        need(all(float(r['area'])==v['integrated_area'] for r in a), k)
        need([int(r['bad']) for r in a]==v['per_corner_errors'], k)
        need(min(int(r['margin']) for r in a)==v['min_width_margin'], k)
        need(total(a,'multi')==v['multi'] and total(a,'clean_duplicate')==v['clean_double'],k)
        need(total(b,'failures')==v['stream_errors'] and total(b,'timeouts')==v['stream_timeouts'],k)
        print(k, 'core um^2', v['area'], 'failed rows', total(a,'bad'),
              'failed batches', total(b,'failures'), 'min high margin ps', v['min_width_margin'])
    need(len(keys)==8 and min(core,key=lambda k:float(core[k]['area']))=='aset0d0','ranking')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rtl', action='store_true', help='use Icarus Verilog for readout and microsteps')
    parser.add_argument('--lean', action='store_true', help='check the two standalone Lean files')
    options = parser.parse_args()
    manifest()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        emit.generate(derive.main(), folder)
        compare()
        if options.rtl:
            refine.main(folder)
            for k in read_json('deliver/hashes.json'):
                subprocess.run(['iverilog','-g2012','-s','cWaitMerge2_1b','-t','null','-f','rtl.f'],
                               cwd=HERE/'deliver'/k, check=True)
        if options.lean:
            for f in ['Join.lean','PulseBound.lean']:
                subprocess.run([os.getenv('LEAN') or 'lean', f], cwd=HERE, check=True)
                print(f, 'OK')
    manifest()
    print('PASS WaitMerge2', 'RTL', options.rtl, 'Lean', options.lean)

if __name__ == '__main__':
    main()
