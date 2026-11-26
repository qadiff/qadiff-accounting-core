#!/usr/bin/env python3
"""Check the axioms of public guarantee theorems using the actual Lean output."""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
# The lake that built Core: LAKE when the caller found one (verify:all and site:build pass theirs), else PATH's.
lake = shutil.which(os.environ.get("LAKE") or "lake") or sys.exit("lake not found: put it on PATH or set LAKE to its path.")
result = subprocess.run([os.path.abspath(lake), "env", "lean", "Audit.lean"], cwd=root, capture_output=True, text=True,
                        check=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
audited = set()
for line in result.stdout.splitlines():
    match = re.search(r"'AccountingCore\.([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
    if not match:
        continue
    audited.add(match[1])
    axioms = set(filter(None, (s.strip() for s in (match[3] or "").split(","))))
    if not axioms <= allowed:
        sys.exit(f"Unapproved axioms for {match[1]}: {sorted(axioms - allowed)}")
expected = set(re.findall(r"#print axioms AccountingCore\.([\w.]+)", (root / "Audit.lean").read_text()))
if audited != expected or not audited:
    sys.exit(f"Missing axiom audit: expected={sorted(expected)}, observed={sorted(audited)}")
print(f"Axiom audit passed for {len(audited)} theorems; only standard Lean axioms are used.")
