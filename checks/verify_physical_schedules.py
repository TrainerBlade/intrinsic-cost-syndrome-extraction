"""Check the actual Table S1 layers directly on Bell pairs with local references.

Uses Stim and the JSON data only. The verifier imports no code from the archive.
All checks in these fifteen CSS examples have positive sign.
Each schedule is tested on a maximally entangled input with one reference
per data qubit. Negative controls corrupt the readout or logical state.
"""

import argparse
import json
import csv
from collections import Counter
from functools import reduce
from operator import xor
from pathlib import Path
from zipfile import ZipFile

import stim


def require(condition, message):
    if not condition:
        raise ValueError(message)


def kernel(rows, n):
    """A GF(2) nullspace basis, with one vector per free coordinate."""
    pivots = {}
    for row in rows:
        for bit, vector in pivots.items():
            if row & bit:
                row ^= vector
        if row:
            pivot = row & -row
            for bit, vector in pivots.items():
                if vector & pivot:
                    pivots[bit] ^= row
            pivots[pivot] = row
    for i in range(n):
        bit = 1 << i
        if bit not in pivots:
            yield bit | sum(p for p, row in pivots.items() if row & bit)


def read_table(path):
    table = {}
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            key = tuple(int(row[k]) for k in ("n", "k", "N"))
            require(key not in table, ("duplicate", key))
            table[key] = tuple(int(row[k]) for k in ("CNOT", "T2", "D"))
    require(len(table) == 15, "Expected the fifteen rows of Table S1")
    return table


def validate(d):
    """Check positive CSS generators and the reconstruction of dependent rows."""
    n, rows, indices = d["n"], d["rows"], d["independent_indices"]
    require(len(indices) == d["rank"] == n - d["k"], "Rank")
    require(all(0 <= i < len(rows) for i in indices), "Check index")
    for x, z, phase in rows:
        require(bool(x) != bool(z) and phase == 0 and 0 < (x | z) < (1 << n), (x, z, phase))
        require(all((x & other_z).bit_count() % 2 == 0 for _, other_z, _ in rows), "Commutation")
    basis = [rows[i][0] | (rows[i][1] << n) for i in indices]
    require(len(d["syndrome_map"]) == len(rows), "Syndrome map")
    for (x, z, _), entry in zip(rows, d["syndrome_map"]):
        require(all(0 <= i < len(basis) for i in entry["xor"]), entry)
        product = reduce(xor, (basis[i] for i in entry["xor"]), 0)
        require(product == (x | (z << n)) and entry["offset"] == 0, entry)


def check_graph(case, d):
    """Reconstruct the edges from the claimed layout, independently of the gate list."""
    n, sites = d["n"], d["hardware"]["N"]
    links = d["hardware"]["edges"]
    edges = {tuple(sorted(e)) for e in links}
    require(len(edges) == len(links) and all(0 <= i < j < sites for i, j in edges), case)
    incidence = {
        (i, q)
        for q, (x, z, _) in zip(d["ancillas"], d["rows"])
        for i in range(n)
        if ((x | z) >> i) & 1
    }
    if case.endswith("-grid"):
        ell = {45: 6, 58: 7}[n]
        side = ell + 3
        require(sites == 2 * side**2, case)
        coords = d["hardware"]["coordinates"]
        pos = {tuple(coord): i for i, coord in enumerate(coords)}
        require(len(pos) == len(coords) == sites, case)
        expected = set()
        for x in range(side):
            for y in range(side):
                leaf, u = pos[2 * x, 2 * y], pos[2 * x + 1, 2 * y + 1]
                if x < ell and y < ell:
                    require(leaf == ell * x + y, "Column pair")
                elif x >= ell and y >= ell:
                    require(leaf == ell**2 + 3 * (x - ell) + y - ell, "Row pair")
                else:
                    require(leaf in d["ancillas"], "Check qubit")
                expected.add(tuple(sorted((u, leaf))))
                for a, b in ((x + 1, y), (x, y + 1)):
                    if a < side and b < side:
                        expected.add(tuple(sorted((u, pos[2 * a + 1, 2 * b + 1]))))
        require(edges == expected, "Incorrect grid")
    elif case == "bb72-proxy":
        base = n + len(d["ancillas"])
        require(d["proxy_sites"] == list(range(base, sites)), "Auxiliary sites")
        degree = Counter(q for edge in edges for q in edge)
        require(sites == 3 * base and all(degree[q] == 2 for q in range(base)), case)
        require(all(degree[q] == 4 for q in range(base, sites)), case)
        owner = {v: u for u, v in edges if u < base}
        require(set(owner) == set(range(base, sites)), "Attachment")
        recovered = [tuple(sorted((owner[u], owner[v]))) for u, v in edges if u >= base]
        require(set(recovered) == incidence and len(recovered) == len(incidence), case)
    else:
        require(sites == n + len(d["ancillas"]) and edges == incidence, case)
        if case.startswith("surface"):
            xy = d["hardware"]["coordinates"]
            require(len(xy) == len(set(map(tuple, xy))) == sites, case)
            require(all(len(pair) == 2 for pair in xy), case)
            require(
                edges
                == {
                    (i, j)
                    for i in range(n)
                    for j in d["ancillas"]
                    if all(abs(a - b) == 1 for a, b in zip(xy[i], xy[j]))
                },
                case,
            )


def expand(d, layers):
    """Purify resets and measurements. Retain every record until the end."""
    n, sites = d["n"], d["hardware"]["N"]
    edges = {tuple(sorted(e)) for e in d["hardware"]["edges"]}
    check_at = {site: i for i, site in enumerate(d["ancillas"])}
    require(len(check_at) == len(d["rows"]) == len(d["ancillas"]), "Check ancillas")
    require(all(n <= site < sites for site in check_at), "Check site")
    labels = d.get("syndrome_records", [])
    explicit = {m["record"]: m["row"] for m in labels}
    require(len(explicit) == len(labels), "Duplicate syndrome record")
    ready = set(range(n))
    records, reports = {}, {}
    extra = sites + n
    cx = two = 0
    circuit = stim.Circuit()
    for i in range(n):
        circuit.append("H", [i])
        circuit.append("CX", [i, sites + i])

    for t, layer in enumerate(layers):
        used = set()
        earlier = set(records)
        has_cx = has_two = False
        for item in layer:
            if isinstance(item, list):
                item = {"op": item[0], "qubits": item[1:]}
            name, qs = item["op"], item["qubits"]
            require(set(item) <= {"op", "qubits", "record", "condition_xor"}, item)
            measured = name in ("M", "MX", "MXX", "MZZ")
            require(("record" in item) == (measured and bool(explicit)), item)
            require(("condition_xor" in item) == (name in ("X", "Z")), item)
            arity = 2 if name in ("CX", "MXX", "MZZ") else 1
            require(len(qs) == len(set(qs)) == arity, item)
            require(not used.intersection(qs) and all(0 <= q < sites for q in qs), (t, item))
            used.update(qs)
            if arity == 2:
                require(tuple(sorted(qs)) in edges, (t, item))
                has_two = True
            if name in ("R", "RX"):
                q = qs[0]
                require(q >= n, "Unexpected reset on data")
                if q in ready:
                    # Retain the old qubit in the environment, import a fresh zero.
                    circuit.append("SWAP", [q, extra])
                    extra += 1
                ready.add(q)
                if name == "RX":
                    circuit.append("H", qs)
                continue
            require(ready.issuperset(qs), (t, "unprepared site", qs))
            if name == "CX":
                circuit.append("CX", qs)
                has_cx = True
            elif measured:
                index = item.get("record", len(records))
                require(index not in records, "Duplicate classical record")
                records[index] = extra
                if "X" in name:
                    circuit.append("H", qs)
                for q in qs:
                    circuit.append("CX", [q, extra])
                if "X" in name:
                    circuit.append("H", qs)
                if arity == 1 and qs[0] in check_at:
                    row = check_at[qs[0]]
                    require(row not in reports, "Repeated readout")
                    require(not explicit or explicit.get(index) == row, "Mislabelled record")
                    reports[row] = extra
                extra += 1
            elif name in ("X", "Z"):
                # XOR feedback is equivalent to one controlled Pauli per record.
                for r in item["condition_xor"]:
                    require(r in earlier, (t, "noncausal correction", r))
                    circuit.append("C" + name, [records[r], qs[0]])
            else:
                raise ValueError(item)
        cx += int(has_cx)
        two += int(has_two)
    require(len(reports) == len(check_at), "Missing syndrome")
    require(not explicit or len(explicit) == len(reports), "Extra report")
    if explicit:
        require(set(records) == set(range(len(records))), "Incomplete record numbering")
    sim = stim.TableauSimulator()
    sim.do(circuit)
    return sim, reports, (cx, two, len(layers))


def test_choi(d, sim, reports):
    n, sites = d["n"], d["hardware"]["N"]

    def observable(axis, mask, start):
        op = stim.PauliString(sim.num_qubits)
        for j in range(n):
            if mask >> j & 1:
                op[start + j] = axis
        return op

    checks = {"X": [], "Z": []}
    for i, (x, z, _) in enumerate(d["rows"]):
        axis = "X" if x else "Z"
        checks[axis].append(x | z)
        for offset in (0, sites):
            op = observable(axis, x | z, offset)
            op[reports[i]] = "Z"
            require(sim.peek_observable_expectation(op) == 1, ("wrong syndrome", i, offset))

    # Pauli operators commuting with the checks preserve the reference correlations.
    dim = 0
    for axis, other in (("X", "Z"), ("Z", "X")):
        for mask in kernel(checks[other], n):
            dim += 1
            op = observable(axis, mask, 0) * observable(axis, mask, sites)
            require(sim.peek_observable_expectation(op) == 1, ("lost coherence", axis, mask))
    require(dim == n + d["k"], ("wrong dimension", dim))
    return 2 * len(reports) + dim


def negative_controls(d, sim, reports):
    """Reject a wrong bit, then a logical X that leaves every syndrome intact."""
    sim.x(reports[0])
    try:
        test_choi(d, sim, reports)
    except ValueError as exc:
        require(exc.args[0] == ("wrong syndrome", 0, 0), exc)
    else:
        raise ValueError("Missed a sign error")
    sim.x(reports[0])
    require(d["k"] > 0, "Logical error control requires an encoded qubit")

    n = d["n"]
    zs = list(kernel([x for x, _, _ in d["rows"]], n))
    xs = kernel([z for _, z, _ in d["rows"]], n)
    logical = next(x for x in xs if any((x & z).bit_count() % 2 for z in zs))
    sim.x(*(j for j in range(n) if (logical >> j) & 1))
    try:
        test_choi(d, sim, reports)
    except ValueError as exc:
        require(exc.args[0][:2] == ("lost coherence", "Z"), exc)
    else:
        raise ValueError("Missed a logical error")


def run(archive, table):
    prefix = "finite-evidence/circuits/published-circuit-study/"
    total = 0
    with ZipFile(archive) as z:
        for row in json.loads(z.read(prefix + "comparison.json")):
            case = row["case"]
            d = json.loads(z.read(prefix + "results/" + case + "/definition.json"))
            validate(d)
            check_graph(case, d)
            if case.endswith(("-grid", "-proxy")):
                base = case.rsplit("-", 1)[0]
                original = json.loads(z.read(prefix + "results/" + base + "/definition.json"))
                require(d["rows"] == original["rows"], ("different checks on new layout", case))
            schedule = row["schedule"]
            require(schedule.startswith(f"results/{case}/"), schedule)
            if case.endswith("-grid"):
                require(d["syndrome_records"], "Missing grid readout map")
                require(schedule.endswith("/physical-schedule.json"), schedule)
            layers = json.loads(z.read(prefix + schedule))
            sim, reports, metrics = expand(d, layers)
            for site in d.get("proxy_sites", []):
                require(sim.peek_z(site) == 1, ("auxiliary qubit not reset", site))
            expected = table.pop((d["n"], d["k"], d["hardware"]["N"]))
            require(metrics == expected, (case, metrics, expected))
            count = test_choi(d, sim, reports)
            total += count
            negative_controls(d, sim, reports)
            print(case, metrics, count, "tests passed, both controls rejected", flush=True)
    require(not table, "Unverified rows")
    print("PASS", total, "physical circuit observables and all Table S1 circuit columns")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Path to finite-evidence.zip")
    parser.add_argument("--table", type=Path, default=Path(__file__).with_name("table-s1.csv"))
    args = parser.parse_args()
    run(args.archive, read_table(args.table))
