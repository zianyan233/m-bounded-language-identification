#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
{
  python3 - <<'PY' || exit 1
from pathlib import Path
import re

source = Path("Displacement.lean").read_text()
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source):
    raise SystemExit("Unexpected declaration or proof escape")
report = Path("build.log").read_text()
if "Build completed successfully" not in report:
    raise SystemExit("No successful Lake build in build.log")
expected = set(re.findall(r"^#print axioms (\S+)", source, re.M))
audits = re.findall(r"'(Displacement\.\w+)' depends on axioms: \[([^\]]*)\]", report)
if len(expected) != 8 or {name for name, _ in audits} != expected:
    raise SystemExit("Axiom audit is incomplete")
for name, axioms in audits:
    if set(axioms.split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axiom set for " + name)
print("Checked all eight axiom reports and the local Lean source.")
PY
  lake env leanchecker -v Displacement || exit 1
  echo "Project kernel replay passed."
} 2>&1 | sed -e "s|$PWD/||g" -e "s|$HOME/|~/|g" | tee audit.log
