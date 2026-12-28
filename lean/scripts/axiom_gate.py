#!/usr/bin/env python3
"""Check the output of `#print axioms`. Names can include Lean prime marks.

Usage: `axiom_gate.py LOG [--require SOURCE]`.  Fails when the log reports an axiom other than the
three standard ones, or when it reports nothing.  With `--require`, every theorem named in a
`#print axioms` command of SOURCE must occur in the log.
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    log = open(sys.argv[1], encoding="utf-8").read()
    found = {}
    for name, axioms in re.findall(r"'([^\s]+)' depends on axioms:\s*\[([^\]]*)\]", log):
        found[name] = {a.strip() for a in axioms.replace("\n", " ").split(",") if a.strip()}
    for name in re.findall(r"'([^\s]+)' does not depend on any axioms", log):
        found[name] = set()
    if not found:
        sys.exit("FAIL no axiom report in the log")
    failed = False
    for name, axioms in found.items():
        extra = sorted(axioms - ALLOWED)
        if extra:
            print(f"FAIL {name}: {', '.join(extra)}")
            failed = True
    if "--require" in sys.argv:
        source = open(sys.argv[sys.argv.index("--require") + 1], encoding="utf-8").read()
        for name in re.findall(r"^#print axioms (\S+)", source, flags=re.M):
            if name not in found:
                print(f"FAIL {name}: no report")
                failed = True
    if failed:
        sys.exit(1)
    print(f"PASS {len(found)} declarations use only propext, Classical.choice, Quot.sound")


main()
