#!/usr/bin/env python3
"""Fail when a compiled source file contains a forbidden token outside comments.

Includes C3 and its root in addition to `IntrinsicCost/`, `Audit/` and
`upstream/Definitions/`.  The statement stubs in `upstream/Theorems/` contain `sorry` by design; they
are never compiled, and `scripts/link_upstream.py` replaces each hole that is used by a proof.

Usage: `scan.py [FILE ...]`.  With arguments only these files are scanned (used by the negative
controls).
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN = ["sorry", "sorryAx", "admit", "native_decide", "axiom", "unsafe", "implemented_by",
             "extern", "opaque", "partial", "skipKernelTC", "ofReduceBool", "trustCompiler",
             "unsafeCast", "csimp"]
PATTERN = re.compile(r"(?<!\w)(" + "|".join(FORBIDDEN) + r")(?![\w])")


def strip_comments(text):
    """Remove line comments, nested block comments and string literals, keeping line breaks."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif depth and two == "-/":
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else "")
            i += 1
        elif two == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main():
    if sys.argv[1:]:
        files = [pathlib.Path(a).resolve() for a in sys.argv[1:]]
    else:
        files = [ROOT / "IntrinsicCost.lean", ROOT / "Audit.lean", ROOT / "C3.lean"]
        for d in ("IntrinsicCost", "Audit", "C3", "upstream/Definitions"):
            files += sorted((ROOT / d).rglob("*.lean"))
    bad = 0
    for f in files:
        for n, line in enumerate(strip_comments(f.read_text()).split("\n"), 1):
            for m in PATTERN.finditer(line):
                print(f"{f.relative_to(ROOT)}:{n}: forbidden token {m.group(1)}")
                bad += 1
    if bad:
        sys.exit(f"FAIL {bad} forbidden token(s)")
    print(f"PASS no forbidden token in {len(files)} source files")


main()
