"""Run the finite checks in a temporary copy. No downloads or repository writes."""
import argparse
import ast
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "finite-evidence"
CHECKS = ROOT / "checks"
STUDY = Path("circuits/published-circuit-study")
MANIFEST_SHA256 = "e487227b256870f25b748bf0b28ae83b86239b5f36098eba9975162c36eb29bf"


def verify():
    manifest = (EVIDENCE / "SHA256.json").read_bytes()
    if sha256(manifest).hexdigest() != MANIFEST_SHA256:
        raise ValueError("The evidence manifest has changed")
    hashes = json.loads(manifest)
    for name, expected in hashes.items():
        if sha256((EVIDENCE / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Digest mismatch for {name}")
    print(f"Verified the manifest and all {len(hashes)} file hashes.", flush=True)
    return [*hashes, "SHA256.json"]


def check_table(packet):
    # Read the claimed rows as data. check_circuits.py later recomputes them.
    tree = ast.parse((packet / "check_circuits.py").read_text())
    table, = [ast.literal_eval(node.value) for node in tree.body
              if isinstance(node, ast.Assign) and any(isinstance(x, ast.Name) and x.id == "TABLE"
                                                     for x in node.targets)]
    columns = ("N", "lower_general", "lower_rank2", "CNOT", "T2", "D")
    with (CHECKS / "table-s1.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    expected = Counter()
    for name, metrics in table.items():
        case = json.loads((packet / STUDY / "results" / name / "definition.json").read_bytes())
        expected[(case["n"], case["k"], *metrics)] += 1
    supplied = Counter(tuple(int(r[k]) for k in ("n", "k", *columns)) for r in rows)
    if len(rows) != 15 or expected != supplied:
        raise ValueError("Table S1 disagrees with the evidence packet")
    print("Matched all 15 Table S1 rows to the replay targets.", flush=True)


def replay(work, files, args):
    packet = work / EVIDENCE.name
    for name in files:
        dest = packet / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(EVIDENCE / name, dest)

    def run(script, *params, isolated=False):
        print(f"\nRunning {Path(script).name}", flush=True)
        flags = ["-I", "-S"] if isolated else []
        subprocess.run([sys.executable, *flags, "-B", script, *params], cwd=packet, check=True)

    check_table(packet)
    run("check_depth.py")
    run(CHECKS / "check_frame.py")
    run(CHECKS / "six_layers_45.py")

    if args.full or args.distances:
        # Feed the independent programs just the inputs from the manifest.
        archive = work / "finite-evidence.zip"
        with ZipFile(archive, "w", compression=ZIP_DEFLATED) as z:
            for name in files:
                z.write(packet / name, Path(packet.name) / name)
    if args.full:
        run("transfer_check.py", isolated=True)
        run("verify_comb.py", "--archive", STUDY / "results")
        run("check_fixtures.py")
        run("check_cuts.py")
        run("audit/seven-upgrades-2026-09-29/02-gross-tightness/check_certificate.py")
        run("check_provenance.py")
        run("check_circuits.py")
        run(STUDY / "six_layer_flows.py")
        run(CHECKS / "verify_physical_schedules.py", archive)
        run(CHECKS / "check_locality.py")
        # These supplementary diagnostics emit JSON beside the script.
        for script in ("check_operational.py", "check_protocols_annuli.py",
                       "verify_annular_rate.py", "uniform-grid-checks.py"):
            shutil.copyfile(CHECKS / script, work / script)
            run(work / script)
        finger = work / "finger"
        subprocess.run(["c++", "-O3", "-std=c++17", "mitten/enumerate_finger.cpp", "-o", finger],
                       cwd=packet, check=True)
        folder = packet / "mitten"
        observed = subprocess.check_output([finger], input=(folder / "finger-150-bases.txt").read_bytes())
        if observed != (folder / "finger-150-enumeration.txt").read_bytes():
            raise ValueError("Mitten finger enumeration differs from the archived output")
        print("Matched both Mitten finger enumerations.", flush=True)
        path = packet / "numerics/results.json"
        expected = json.loads(path.read_bytes())
        run("numerics/chi_table.py")
        observed = json.loads(path.read_bytes())
        for result in [expected, observed]:
            for field in ("python", "numpy", "elapsed_seconds"):
                result.pop(field, None)
        if expected != observed or not observed["claimed_table_reproduced"]:
            raise ValueError("The balanced search differs from the archived results")
        print("Matched the seeded search, including saved witnesses.", flush=True)
    if args.colors:
        for case, params in [("color19", ["1"]), ("color37", ["13", "40000000"])]:
            data = STUDY / "results" / case
            out = work / (case + ".json")
            run(STUDY / "six_layer_search.py", data / "definition.json", out, *params)
            if json.loads(out.read_bytes()) != json.loads((packet / data / "six-layer-schedule.json").read_bytes()):
                raise ValueError(f"Regenerated schedule differs for {case}")
            print(f"Matched the {case} gate list.", flush=True)
    if args.distances:
        run(CHECKS / "check_distances.py", archive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="run the full offline certificate replay and balanced search")
    parser.add_argument("--distances", action="store_true", help="also enumerate logical supports for seven CSS codes")
    parser.add_argument("--colors", action="store_true", help="also regenerate both color-code schedules with Python 3.14")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O or PYTHONOPTIMIZE so all assertions are active.")
    files = verify()
    with tempfile.TemporaryDirectory(prefix="syndrome-") as d:
        replay(Path(d), files, args)
    print("\nPASS: all requested checks completed.")


if __name__ == "__main__":
    main()
