#!/bin/sh
# Run from any directory. Requires the pinned Lean toolchain and Python 3.9+.
set -eu
cd "$(dirname "$0")"
lake build
out=$(lake env lean Audit.lean) || { printf '%s\n' "$out" >&2; exit 1; }
printf '%s\n' "$out"
printf '%s\n' "$out" | python3 -c '
import re, sys
expected = open("Audit.lean", encoding="utf-8").read().count("#print axioms ")
answers = re.findall(r"\x27([^\x27]+)\x27 (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", sys.stdin.read())
if len({name for name, _ in answers}) != expected or not expected:
    sys.exit("Missing or duplicate axiom report")
for name, deps in answers:
    extra = set(deps.split(", ")) - {"", "propext", "Classical.choice", "Quot.sound"}
    if extra:
        sys.exit(f"{name} uses {extra}")
print(f"Checked {expected} distinct theorem dependencies.")
'
for suite in Clique Width Membership Dichotomy General; do
    lake env lean --run "${suite}Check.lean"
done
python3 GridCheck.py
python3 ReviewCheck.py
