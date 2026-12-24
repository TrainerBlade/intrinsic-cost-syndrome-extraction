"""Independent Stim flow check of the two six-layer color-code schedules.

Run from the archive root: python -B circuits/published-circuit-study/six_layer_flows.py
Each given check must be returned by its own measurement record and preserved, X^n and Z^n
must be preserved, and exchanging two CNOT layers so that the interleaving parity fails must
be rejected (negative control). Requires Stim.
"""
import json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import lab  # noqa: E402
import stim  # noqa: E402

def build(steps):
    c = stim.Circuit(); order = []
    for layer in steps:
        for name, *qs in layer:
            c.append(name, qs)
            if name in ('M', 'MX'):
                order.append(qs[0])
        c.append('TICK')
    return c, order

for case in ('color19', 'color37'):
    root = HERE / 'results' / case
    d = json.loads((root / 'definition.json').read_text())
    steps = json.loads((root / 'six-layer-schedule.json').read_text())
    lab.validate_definition(d)
    assert not lab.properness(d, steps), case
    c, order = build(steps); n = d['n']; nm = len(order); flows = []
    for row, anc in zip(d['rows'], d['ancillas']):
        x, z = row[0], row[1]
        P = '*'.join(('X' if x >> q & 1 else 'Z') + str(q) for q in range(n) if (x | z) >> q & 1)
        flows += [stim.Flow(f'{P} -> rec[{order.index(anc) - nm}]'), stim.Flow(f'{P} -> {P}')]
    ax = '*'.join(f'X{q}' for q in range(n)); az = '*'.join(f'Z{q}' for q in range(n))
    flows += [stim.Flow(f'{ax} -> {ax}'), stim.Flow(f'{az} -> {az}')]
    assert c.has_all_flows(flows), case
    control = None
    for i in range(1, len(steps) - 1):
        for j in range(i + 1, len(steps) - 1):
            alt = list(steps); alt[i], alt[j] = steps[j], steps[i]
            if lab.properness(d, alt):
                control = (i, j, build(alt)[0].has_all_flows(flows)); break
        if control:
            break
    assert control and control[2] is False, case
    m = lab.hardware_metrics(d, steps)
    print(case, len(flows), 'flows hold;', 'CNOT layers', m['CX_containing_depth'], 'total', m['total_quantum_depth'],
          '; exchanging layers', control[:2], 'is rejected', flush=True)
print('PASS: both six-layer color-code schedules and their negative controls.')
