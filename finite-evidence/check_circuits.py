"""Replay the schedules displayed in Table S1 and recompute their printed bounds."""
from fractions import Fraction
import json
from math import ceil
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_depth import check_depth, lower_bounds
from transfer_check import geometry
from verify_comb import checks_from_paths

HERE = Path(__file__).resolve().parent
# N, general, rank-two, CNOT, two-qubit and total depth, in the printed order.
TABLE = {
    'bb72': (144,2,2,7,7,9), 'bb108': (216,2,2,7,7,9),
    'bb72-proxy': (432,2,2,35,35,37), 'hgp45': (81,3,3,6,6,8),
    'hgp45-grid': (162,7,11,18,54,148), 'hgp58': (100,3,3,8,8,10),
    'hgp58-grid': (200,7,11,20,60,164), 'lp40': (80,2,2,4,4,6),
    'qt60': (120,2,2,12,12,14), 'qt144': (288,2,2,15,15,17),
    'color19': (37,3,3,6,6,8), 'color37': (73,3,3,6,6,8),
    'steane7-asc': (13,3,3,6,6,8), 'surface3-native': (17,4,4,4,4,6),
    'surface5-native': (49,4,4,4,4,6),
}

def read(path):
    return json.loads(path.read_text())

def replay(case, study):
    sys.path.insert(0, str(study))
    import readback
    if sys.platform != 'darwin':
        import core
        # Only the NSProcessInfo telemetry is specific to macOS.
        core.thermal = lambda: 'not sampled'
    sys.argv = [sys.argv[0], case]
    readback.main()

def check_transfer():
    """Tie the generated Choi checks and incidence edges to the path construction."""
    for d in (3, 4, 5):
        faces, generators = geometry(d)
        n = d * d
        checks = checks_from_paths(d, d)
        supports = {axis: [] for axis in ('Z', 'X')}
        for (_, _, axis), points in checks.items():
            supports[axis].append(sum(1 << (r*d + c) for r, c in points))
        expected = sorted(supports['Z'] + supports['X'])
        assert sorted(sum(1 << q for q in face) for face in faces) == expected
        logical = [(1 << d) - 1, sum(1 << (r*d) for r in range(d))]
        for axis, rows, mask in zip(('Z', 'X'), generators, logical, strict=True):
            part = supports[axis]
            paired = [mask | (mask << n)]
            assert sorted(rows) == sorted(part + [m << n for m in part] + paired)
    subprocess.run([sys.executable, '-I', '-S', '-B', HERE / 'transfer_check.py'], check=True)


def run():
    with tempfile.TemporaryDirectory() as tmp:
        copied = Path(tmp) / 'circuits'
        shutil.copytree(HERE / 'circuits', copied)
        study = copied / 'published-circuit-study'
        cases = {r['case']: r for r in read(study / 'comparison.json')}
        explicit = check_depth(study / 'results')
        # The C++ checker terminates with a nonzero status if a schedule
        # survives. The Python certificate links its masks to this archive.
        program = Path(tmp) / 'verify_three'
        subprocess.run(['c++', '-std=c++17', '-O3', HERE / 'verify_three.cpp',
                        '-o', program], check=True)
        subprocess.run([program], check=True)
        check_transfer()
        subprocess.run(['c++', '-std=c++17', '-O3', HERE / 'verify_strips.cpp',
                        '-o', program], check=True)
        subprocess.run([program], check=True)
        subprocess.run([sys.executable, '-B', HERE / 'check_hgp45.py'], check=True)
        for case in ['tiny-adaptive', *TABLE]:
            subprocess.run([sys.executable, '-B', str(Path(__file__).resolve()), case, str(study)],
                           check=True)
            if case == 'tiny-adaptive':
                continue
            root = study / 'results' / case
            rb = read(root / 'readback.json')['checks']
            assert rb['cut']['exact_rational_edge_inequalities']
            assert rb['cut']['independent_dense_binary_ranks']
            variant = cases[case]['chosen_variant']
            verified = rb if variant == 'source' else rb[variant]
            metrics = verified['metrics']
            definition = read(root / 'definition.json')
            searched = Fraction(read(root / 'cut-certificate.json')['rank2_ratio'])
            ratio, charge = explicit.get(case, (searched, ceil(searched)))
            assert ratio >= searched and ratio == Fraction(cases[case]['rank2_ratio']), case
            general, restricted = lower_bounds(definition, charge)
            if case in ('surface3-native', 'surface5-native'):
                general = max(general, 4)
            assert general == cases[case]['general_two_qubit_depth_lower'], case
            assert general == cases[case]['general_total_depth_lower'], case
            assert restricted == cases[case]['rank2_two_qubit_depth_lower'], case
            actual = (definition['hardware']['N'], general, restricted,
                      metrics['CX_containing_depth'], metrics['two_qubit_depth'],
                      metrics['total_quantum_depth'])
            assert actual == TABLE[case], (case, actual, TABLE[case])
            print(case, actual, flush=True)
        print('PASS: all 15 displayed rows for 12 codes, plus the small adaptive-gadget control.')

if __name__ == '__main__':
    if len(sys.argv) == 3:
        replay(sys.argv[1], Path(sys.argv[2]))
    else:
        run()
