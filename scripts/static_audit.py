#!/usr/bin/env python3
"""Static TCB audit for the zero-Mathlib Lean 4.36.0 EulerGamma repository."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"^\s*unsafe\b")),
    ("implemented_by", re.compile(r"implemented_by")),
    ("partial", re.compile(r"^\s*(?:private\s+)?partial\b")),
]


def main() -> int:
    files = [LEAN_DIR / "EulerGamma.lean"] + sorted((LEAN_DIR / "EulerGamma").glob("*.lean"))
    total_loc = 0
    total_pub = 0
    total_all = 0
    hits = []

    for p in files:
        lines = p.read_text(encoding="utf-8").splitlines()
        total_loc += len(lines)
        in_block = False
        for idx, line in enumerate(lines, 1):
            if "/-" in line and "-/" not in line:
                in_block = True
            if in_block:
                if "-/" in line:
                    in_block = False
                continue
            code = re.sub(r"/-.*?-/", "", line.split("--")[0])
            for name, rx in FORBIDDEN:
                if rx.search(code):
                    hits.append((p.name, idx, name, line.strip()))
            if re.match(r"^\s*(?:theorem|lemma)\s+", code):
                total_pub += 1
                total_all += 1
            elif re.match(r"^\s*(?:private|protected)\s+(?:theorem|lemma)\s+", code):
                total_all += 1

    print(f"Files audited: {len(files)}")
    print(f"Total LOC    : {total_loc:,}")
    print(f"Theorems     : {total_pub} public / {total_all} total")
    print(f"Forbidden    : {len(hits)}")
    for h in hits:
        print("  FAIL:", h)
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main())
