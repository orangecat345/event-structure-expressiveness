"""Rebuild the context experiments with no external Python package."""
from pathlib import Path
import subprocess,sys

import binary
import lift
import static_test
import tree
import small_tree
import projection
import graphs
import compact
import raw_compact
import surplus
import prime_surplus
import grouped
import grouped_finite
import prime_grouped
import prime_joint
import layered
import adapted
import bits
import parity
import opposite
import pool
import exposure
import exposure_order
import wires
import anchors
import reuse
import plain
import one_signal
import local_probes
import address
import fixed_weight
import deferred
import probe_search
import deferred_channel
import cube_check
import square_check
import square_loose
import square_orbits


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for arg in ['--version','Context.lean','Static.lean','Projection.lean','Compact.lean',
                'Surplus.lean','Grouped.lean','PrimeGrouped.lean','Grid.lean','Residual.lean','Flip.lean',
                'Empty.lean','Corners.lean','Layered.lean','Bits.lean','Parity.lean',
                'Opposite.lean','Pool.lean','Exposure.lean','Wires.lean','Cube.lean',
                'Anchors.lean','Reuse.lean','Plain.lean','LocalProbes.lean','Address.lean',
                'Deferred.lean']:
        log=subprocess.check_output(['lean',arg],cwd=Path(__file__).resolve().parent,encoding='utf8')
        if 'sorryAx' in log or 'warning:' in log:raise RuntimeError(log)
        print(log,end='')
    lift.check()
    binary.check()
    static_test.main()
    projection.check()
    graphs.check()
    compact.check()
    raw_compact.check()
    surplus.check()
    prime_surplus.check()
    grouped.check()
    grouped_finite.check()
    prime_grouped.check()
    prime_joint.check()
    layered.check()
    adapted.check()
    bits.check()
    parity.check()
    opposite.check()
    pool.check()
    exposure.check()
    exposure_order.check()
    wires.check()
    anchors.check()
    reuse.check()
    plain.check()
    one_signal.check()
    local_probes.check()
    address.check()
    fixed_weight.check()
    deferred.check()
    probe_search.hashes()
    deferred_channel.check()
    cube_check.check()
    square_check.check()
    square_loose.check()
    square_orbits.check()
    for script in ['residual.py','blind.py','two.py','flip.py','empty.py','corners.py']:
        print(subprocess.check_output([sys.executable,'-B',script],
                                      cwd=Path(__file__).resolve().parent,encoding='utf8'),end='')
    tree.check()
    small_tree.check()


if __name__=='__main__':check()
