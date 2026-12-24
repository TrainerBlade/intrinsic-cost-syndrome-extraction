"""Regenerate finite recipe instances and check source-to-schedule mappings."""
from collections import defaultdict
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
STUDY = ROOT / "circuits/published-circuit-study"
sys.path.insert(0, str(STUDY))

from extra_cases import color, saved_steane, proxy
from tanner_cases import hgp, lifted, quantum_tanner, surface


def read(case, name):
    return json.loads((STUDY / "results" / case / name).read_text())


def check_construction(case, built, schedule="source-schedule.json"):
    definition, layers = built
    assert definition["rows"] == read(case, "definition.json")["rows"], case
    assert [[list(gate) for gate in layer] for layer in layers] == read(case, schedule), case
    print(case, "regenerated rows and", schedule)


def check_bb(case, ell):
    # Table 3 of Bravyi et al. gives (ell,6), A=x^3+y+y^2, B=y^3+x+x^2.
    # Compare the directed gates of Table 5, independently of the constructor.
    size = ell * 6
    exponents = {"A1": (3,0), "A2": (0,1), "A3": (0,2),
                 "B1": (0,3), "B2": (1,0), "B3": (2,0)}
    bands = [["RZA1"], ["XLA2", "RZA3"], ["XRB2", "LZB1"],
             ["XRB1", "LZB2"], ["XRB3", "LZB3"], ["XLA1", "RZA2"], ["XLA3"]]
    circuit = read(case, "source-schedule.json")
    observed = [sorted(tuple(gate[1:]) for gate in layer if gate[0] == "CX")
                for layer in circuit]
    observed = [layer for layer in observed if layer]
    expected = []
    for band in bands:
        gates = []
        for label in band:
            direction, term = label[:2], label[2:]
            dx, dy = exponents[term]
            for i in range(size):
                sign = 1 if direction.startswith("X") else -1
                shifted = (i%ell + sign*dx)%ell + ell*((i//ell + sign*dy)%6)
                if sign==1:
                    gates.append((2*size+i, (direction=="XR")*size+shifted))
                else:
                    gates.append(((direction=="RZ")*size+shifted, 3*size+i))
        expected.append(sorted(gates))
    assert observed == expected, case
    print(case, "all seven directed Table 5 CNOT layers")


def check_bus(case):
    definition = read(case, "definition.json")
    calls = read(case, "gadget-calls.json")
    registry = read(case, "gadgets.json")
    concrete = read(case, "physical-schedule.json")
    skeleton = read(case, "skeleton.json")
    # A verified fan-out (fan-in for dual=True) has terminal 0 as its hub.
    # Distinct simultaneous calls have disjoint terminals. Gates WITHIN each
    # fan commute at their common hub and occupy successive skeleton layers.
    by_start = defaultdict(list)
    for call in calls:
        g = registry[call["gadget_key"]]["gadget"]
        terminals = call["physical_sites"][:g["terminal_count"]]
        by_start[call["start_layer"]].append((terminals, g["dual"]))
    rebuilt = []
    record_map = []
    for time, layer in enumerate(concrete):
        if time in by_start:
            simultaneous = by_start[time]
            terminals = [q for group,_ in simultaneous for q in group]
            assert len(terminals)==len(set(terminals)), case
            for j in range(1, max(len(group) for group,_ in simultaneous)):
                band = [("CX",group[j],group[0]) if dual else ("CX",group[0],group[j])
                        for group,dual in simultaneous if j < len(group)]
                rebuilt.append(sorted(band))
        local = []
        for event in layer:
            qs = event["qubits"]
            if len(qs)!=1 or qs[0] not in definition["ancillas"]:
                continue
            if event["op"] in {"M", "MX", "R", "RX"}:
                local.append((event["op"], qs[0]))
            if event["op"] in {"M", "MX"}:
                record_map.append((event["record"],definition["ancillas"].index(qs[0])))
        if local:
            rebuilt.append(sorted(local))
    expected = [sorted(tuple(gate) for gate in layer) for layer in skeleton]
    assert rebuilt == expected, case
    assert sorted(record_map) == sorted((r["record"], r["row"]) for r in definition["syndrome_records"])
    print(case, len(calls), "gadget terminal maps;", len(rebuilt), "skeleton layers;", len(record_map), "signed check records")


def main():
    check_bb("bb72", 6)
    check_bb("bb108", 9)
    for v in (6, 7):
        case = f"hgp{v*v+9}"
        check_construction(case, hgp(v))
        check_bus(case+"-grid")
    check_construction("lp40", lifted("lp40", [[[0],[1]],[[2],[0]]], [[[0],[2]],[[1],[0]]], 5, {}))
    for n in (60,144):
        case=f"qt{n}"
        check_construction(case, quantum_tanner(n), "alternating-schedule.json")
    assert read("qt60", "alternating-schedule.json") == read("qt60", "source-schedule.json")
    chosen = {row["case"]: row for row in json.loads((STUDY/"comparison.json").read_text())}
    from check_hgp45 import reconstruct
    assert chosen["hgp45"]["chosen_variant"] == "six-layer"
    assert reconstruct() == read("hgp45", "six-layer-schedule.json")
    print("HGP45 regenerated the six-layer schedule as well as the product schedule")
    assert chosen["qt144"]["chosen_variant"] == "matching"
    for n in (19,37):
        check_construction(f"color{n}", color(n))
    check_construction("steane7-asc", saved_steane())
    for distance in (3,5):
        case = f"surface{distance}-native"
        d, layers = surface(distance)
        assert d["rows"] == read(case, "definition.json")["rows"]
        cx_bands = [[g for g in layer if g[0]=="CX"] for layer in layers]
        selected = read(case,"source-schedule.json")
        assert [[list(gate) for gate in layer] for layer in cx_bands if layer] == selected[1:-1], case
        print(case, "four CNOT bands from regenerated Stim circuit")
    check_construction("bb72-proxy", proxy())


if __name__ == "__main__":
    main()
