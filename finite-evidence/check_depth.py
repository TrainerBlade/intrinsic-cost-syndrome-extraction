"""Replay four explicit depth certificates using only the Python standard library.

Run python -B check_depth.py in the supplement, or pass the path to the
published-circuit-study/results directory as a positional argument.
"""
import argparse
import json
from fractions import Fraction
from math import ceil
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def binary_rank(vectors):
    """Eliminate binary columns, stored as integers indexed by check row."""
    pivots = {}
    for value in vectors:
        while value:
            low = value & -value
            if low not in pivots:
                pivots[low] = value
                break
            value ^= pivots[low]
    return len(pivots)


def check_rows(definition, expected, k):
    """Check positive CSS signs, ordered supports, commutation and dimension."""
    n = definition["n"]
    rows = definition["rows"]
    require(rows == expected, "check support, order or phase mismatch")
    require(definition["ancillas"] == list(range(n, n + len(rows))), "readout labels")
    for x, _, _ in rows:
        for _, z, _ in rows:
            require((x & z).bit_count() % 2 == 0, "anticommuting checks")
    columns = []
    for q in range(n):
        columns.append(tuple(
            sum(((row[axis] >> q) & 1) << j for j, row in enumerate(rows))
            for axis in (0, 1)
        ))
    rank = binary_rank(c for pair in columns for c in pair)
    require(rank == len(rows) == definition["rank"], "dependent rows or wrong rank")
    require(n - rank == k == definition["k"], "code dimension")
    return columns


def edge(a, b):
    return min(a, b), max(a, b)


def check_graph(definition, coordinates, expected_edges):
    hardware = definition["hardware"]
    require(hardware["N"] == len(coordinates), "site count")
    require(hardware["coordinates"] == coordinates, "site placement")
    edges = {edge(a, b) for a, b in hardware["edges"]}
    require(len(edges) == len(hardware["edges"]), "duplicate edges")
    require(edges == expected_edges, "hardware edges")
    return edges


def incidence_edges(definition):
    return {
        edge(a, q)
        for a, (x, z, _) in zip(definition["ancillas"], definition["rows"], strict=True)
        for q in range(definition["n"]) if (x | z) >> q & 1
    }


def verify_schedule(definition, edges, layers):
    """Check the entire binary map between preparation and native readout.

    X ancillas start in |+>, Z ancillas in |0>. For computational inputs
    (v, a, b) the CNOTs must give (v + H_X^T a, a, b + H_Z v).
    X readout Fourier-projects onto the X eigenspace and Z readout reports
    H_Z v. With the verified bases and signs this yields each joint projector,
    including coherences, by linearity. No phases occur in a CNOT permutation.
    """
    rows = definition["rows"]
    ancillas = definition["ancillas"]
    x_ancillas = {a for a, (x, _, _) in zip(ancillas, rows, strict=True) if x}
    initial = [["RX" if a in x_ancillas else "R", a] for a in ancillas]
    final = [["MX" if a in x_ancillas else "M", a] for a in ancillas]
    require(sorted(layers[0]) == sorted(initial), "ancilla preparation")
    require(sorted(layers[-1]) == sorted(final), "ancilla readout")
    images = [1 << q for q in range(definition["hardware"]["N"])]
    target = images.copy()
    for a, (x, z, _) in zip(ancillas, rows, strict=True):
        target[a] ^= z
        for q in range(definition["n"]):
            if x >> q & 1:
                target[q] ^= 1 << a
    for layer in layers[1:-1]:
        used = set()
        require(layer, "empty CNOT layer")
        for gate, control, dest in layer:
            require(gate == "CX" and edge(control, dest) in edges, "nonlocal or invalid gate")
            require(used.isdisjoint((control, dest)), "simultaneous gates share a site")
            used.update((control, dest))
            images[dest] ^= images[control]
    require(images == target, "CNOT circuit changes the measurement map")
    return len(layers) - 2, len(layers)


def boundary_edges(edges, cut):
    return {(u, v) for u, v in edges if (u in cut) != (v in cut)}


def layer_capacity(depth, restricted):
    """Integer charges per occupied site over the two-qubit layers.

    Each edge has an ancilla endpoint. A fixed branch contracts that site's
    input and output in the one-layer case. With two or more layers the two
    ends contribute at most one each. Interior layers can contribute two.
    """
    if depth <= 1:
        return 0
    if depth == 2:
        return 2
    return depth if restricted else 2 * depth - 2


def lower_bounds(definition, demand):
    n = definition["n"]
    require(all(max(a, b) >= n for a, b in definition["hardware"]["edges"]),
            "data-data edge invalidates endpoint argument")
    require(demand > 0, "empty demand")
    bounds = []
    for restricted in (False, True):
        depth = 0
        while layer_capacity(depth, restricted) < demand:
            depth += 1
        bounds.append(depth)
    return tuple(bounds)


def hgp45_parity(columns, edges, cuts, ports, ranks, full, demand, verbose):
    """Exclude integer capacity ten, even when interior edges cost two."""
    inner, outer = cuts[:2]
    # The pair at (0,5) is the last entry in the first row of the leaf
    # square. Recover its bus partner from the actual graph.
    leaf = 5
    incident = [e for e in edges if leaf in e]
    require(len(incident) == 1, "diagonal leaf degree")
    pair = set(incident[0])
    port, = pair - {leaf}
    require(port in ports and {leaf} in cuts[2:], "flipped pair placement")
    require(inner.isdisjoint(pair) and pair <= outer, "flipped pair membership")
    inward = {e for e in boundary_edges(edges, inner) if port in e}
    outward = {e for e in boundary_edges(edges, outer) if port in e}
    require(inward | outward | set(incident) == {e for e in edges if port in e},
            "diagonal vertex has unaccounted edges")
    changed = inward | outward
    data = set(range(len(columns)))
    shifts = []
    expected = [(23, 36), (27, 34)]
    for cut, previous, target in zip((inner, outer), ranks[:2], expected, strict=True):
        modified = cut ^ pair
        require(boundary_edges(edges, modified) == boundary_edges(edges, cut) ^ changed,
                "flipped boundary")
        ranks_after = tuple(binary_rank(c for q in sites for c in columns[q])
                            for sites in (data & modified, data - modified))
        require(ranks_after == target, "flipped ranks")
        shifts.append(sum(ranks_after) - sum(previous))
        if verbose:
            print(f"  HGP45 flipped pair {sorted(pair)}: ranks {ranks_after}, "
                  f"chi {sum(ranks_after) - full}")
    require(shifts == [1, -1], "flipped demands")
    require(demand == 10 * len(ports) and len(ports) == 6, "saturation")
    singleton = sum(ranks[cuts.index({leaf})]) - full
    require(singleton == 2, "leaf cost")
    # At capacity ten every cut is tight and so is each of the six ports.
    # Merging the pair into the inner cut adds outward and removes inward
    # charges. Removing it from the outer cut does the opposite.
    for inward_charge in range(10 - singleton + 1):
        outward_charge = 10 - singleton - inward_charge
        difference = outward_charge - inward_charge
        require(difference < shifts[0] or -difference < shifts[1],
                "integer solution to flipped constraints")
    return 11


def check_boundaries(edges, cuts, ports):
    """Each crossing consumes exactly one port and belongs to exactly one cut."""
    covered = set()
    for cut in cuts:
        boundary = boundary_edges(edges, cut)
        require(covered.isdisjoint(boundary), "boundary edge used twice")
        require(all((u in ports) != (v in ports) for u, v in boundary), "port coverage")
        covered.update(boundary)
    require(covered == {(u, v) for u, v in edges if u in ports or v in ports},
            "incomplete port boundary")


def must_reject(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise AssertionError(f"negative control passed: {check.__name__}")


def certificate(case, columns, edges, cuts, ports, expected_ranks, layers, witness, verbose):
    check_boundaries(edges, cuts, ports)
    must_reject(check_boundaries, edges, cuts + [cuts[0]], ports)
    must_reject(check_boundaries, edges, cuts, ports - {min(ports)})
    bad = [layer.copy() for layer in layers]
    gate, a, b = bad[1][0]
    bad[1][0] = [gate, b, a]
    definition, schedule_edges = witness
    upper = verify_schedule(definition, schedule_edges, layers)
    must_reject(verify_schedule, definition, schedule_edges, bad)

    data = set(range(len(columns)))

    def rank(sites):
        return binary_rank(c for q in sites for c in columns[q])

    full = rank(data)
    ranks = [(rank(data & cut), rank(data - cut)) for cut in cuts]
    require(ranks == expected_ranks, f"{case} restricted ranks {ranks}")
    demands = [left + right - full for left, right in ranks]
    ratio = Fraction(sum(demands), len(ports))
    charge = ceil(ratio)
    if case == "hgp45-grid":
        charge = hgp45_parity(columns, edges, cuts, ports, ranks, full, sum(demands), verbose)
    if verbose:
        print(f"{case}: ranks {ranks}, chi {demands}, demand/capacity "
              f"{sum(demands)}/{len(ports)}, required capacity >= {charge}, "
              f"{definition['name']} two-qubit/total witness {upper[0]}/{upper[1]}")
    return ratio, charge, upper


def check_spacetime_inputs(rows):
    """Tie the standalone 17-site calculation to the archived CSS checks."""
    x_checks = sorted(x for x, _, _ in rows if x)
    z_checks = sorted(z for _, z, _ in rows if z)
    require(x_checks == [3, 54, 216, 384], "17-site X masks")
    require(z_checks == [27, 36, 72, 432], "17-site Z masks")
    logical_x, logical_z = 73, 7
    require(all((x & logical_z).bit_count() % 2 == 0 for x in x_checks), "logical Z")
    require(all((z & logical_x).bit_count() % 2 == 0 for z in z_checks), "logical X")
    require((logical_x & logical_z).bit_count() % 2 == 1, "logical commutator")


def surface(results, d, verbose):
    case = f"surface{d}-native"
    root = results / case
    definition = read(root / "definition.json")
    n = d * d
    require(definition["n"] == n, "surface data size")
    data = [(2*x + 1, 2*y + 1) for y in range(d) for x in range(d)]
    checks = []
    expected = []
    for y in range(d + 1):
        for x in range(d + 1):
            is_x = (x + y) % 2 == 1
            if (x in (0, d) and is_x) or (y in (0, d) and not is_x):
                continue
            checks.append((2*x, 2*y))
            support = sum(1 << q for q, (u, v) in enumerate(data)
                          if abs(u - 2*x) == abs(v - 2*y) == 1)
            expected.append([support, 0, 0] if is_x else [0, support, 0])
    columns = check_rows(definition, expected, 1)
    if d == 3:
        check_spacetime_inputs(definition["rows"])
    edges = check_graph(definition, [list(p) for p in data + checks], incidence_edges(definition))

    # Columns start at zero. Both cuts include every check touching row zero.
    top = set(range(d))
    ports = set(range(d, 2*d))
    common = top | {a for q, a in edges if q in top}
    cuts = [common | set(range(d + parity, 2*d, 2)) for parity in (0, 1)]
    expected_ranks = {3: [(7, 6), (6, 7)], 5: [(12, 21), (11, 22)]}
    layers = read(root / "source-schedule.json")
    ratio, charge, upper = certificate(case, columns, edges, cuts, ports, expected_ranks[d],
                               layers, (definition, edges), verbose)
    require(ratio == Fraction(4*d - 2, d) and charge == upper[0] == 4, "surface depth")
    require(upper[1] == 6, "surface native total depth")
    return case, (ratio, charge)


def hgp(results, length, verbose):
    n = length**2 + 9
    case = f"hgp{n}-grid"
    grid = read(results / case / "definition.json")
    tanner_root = results / f"hgp{n}"
    tanner = read(tanner_root / "definition.json")
    require(grid["n"] == tanner["n"] == n, "HGP data size")

    # The seed columns are 1,...,length, with the low bit first. Main sites
    # are ordered by block: variable pairs, check pairs, X checks, Z checks.
    variables = range(length)
    checks = range(length, length + 3)
    main = [(x, y) for xs, ys in ((variables, variables), (checks, checks),
                                   (checks, variables), (variables, checks))
            for x in xs for y in ys]

    def incident(v, c):
        return ((v + 1) >> (c - length)) & 1

    expected = []
    for x, y in main[n:]:
        if x in checks:
            support = sum(1 << q for q, (u, v) in enumerate(main[:n])
                          if (v == y and incident(u, x)) or (u == x and incident(y, v)))
            expected.append([support, 0, 0])
        else:
            support = sum(1 << q for q, (u, v) in enumerate(main[:n])
                          if (u == x and incident(v, y)) or (v == y and incident(x, u)))
            expected.append([0, support, 0])
    columns = check_rows(grid, expected, n - 6*length)
    check_rows(tanner, expected, n - 6*length)
    tanner_edges = check_graph(tanner, [[2*x, 2*y, 0] for x, y in main], incidence_edges(tanner))
    width = length + 3
    bus = {(x, y): len(main) + x*width + y for x in range(width) for y in range(width)}
    coords = [[2*x, 2*y] for x, y in main] + [[2*x + 1, 2*y + 1] for x, y in bus]
    expected_edges = {edge(q, bus[p]) for q, p in enumerate(main)}
    for (x, y), q in bus.items():
        for neighbor in ((x + 1, y), (x, y + 1)):
            if neighbor in bus:
                expected_edges.add(edge(q, bus[neighbor]))
    edges = check_graph(grid, coords, expected_edges)

    diagonal = [q for q, (x, y) in enumerate(main) if x + y == length - 1]
    require(len(diagonal) == length and max(diagonal) < n, "diagonal data leaves")
    ports = {bus[main[q]] for q in diagonal}
    cuts = []
    for limit in (length - 2, length - 1):
        leaves = {q for q, (x, y) in enumerate(main) if x + y <= limit}
        cuts.append(leaves | {bus[main[q]] for q in leaves})
    cuts.extend({q} for q in diagonal)
    ranks = {6: [(22, 36), (28, 34)], 7: [(28, 42), (34, 40)]}
    expected_ranks = ranks[length] + [(2, 6*length)] * length
    layers = read(tanner_root / ("six-layer-schedule.json" if n == 45 else "source-schedule.json"))
    ratio, charge, upper = certificate(case, columns, edges, cuts, ports, expected_ranks,
                               layers, (tanner, tanner_edges), verbose)
    require(upper == ((6, 8) if n == 45 else (8, 10)), "Tanner witness depths")
    require(charge == 11 > upper[1], "bus vs Tanner depth")
    return case, (ratio, charge)


def check_depth(results, verbose=False):
    certificates = dict(surface(results, d, verbose) for d in (3, 5))
    certificates.update(hgp(results, length, verbose) for length in (6, 7))
    for case, (_, demand) in certificates.items():
        definition = read(results / case / "definition.json")
        bounds = lower_bounds(definition, demand)
        expected = (3, 4) if case.startswith("surface") else (7, 11)
        require(bounds == expected, "two-qubit depth lower bounds")
        if verbose:
            print(f"{case}: cut-based general/restricted lower bounds {bounds[0]}/{bounds[1]}")
    return certificates


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parent / "circuits/published-circuit-study/results"
    parser.add_argument("results", nargs="?", type=Path, default=default)
    check_depth(parser.parse_args().results, verbose=True)
    print("PASS: four depth certificates, four CNOT witnesses and twelve negative controls.")
    print("For the general four-layer bounds run verify_three.cpp (17 sites) "
          "and transfer_check.py (31 and 49 sites).")
