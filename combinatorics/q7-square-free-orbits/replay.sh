#!/bin/bash
# All outputs are scratch files below private/. Run from the package root.
set -euo pipefail
mkdir -p private
python3 -B Antipodes.py
python3 -B encode.py
python3 -B Inclusion.py
if test -f private/q7_orbit_witnesses.json && test -f private/q7_orbit_census.json; then
    python3 -B Upstream.py
fi
if test -f private/raw1 && test -f private/raw2 && test -f private/raw3; then
    python3 -B Antipodes.py private/raw1 private/raw2 private/raw3
fi
cmpfile () {
  "${CXX:-c++}" -O3 -std=c++17 "$1.cpp" -o "private/$1"
}
cmpfile verify
private/verify master.csv | tee private/check-master.log
grep -Fq 'Total 1416 orbits, 262019520 labelled solutions' private/check-master.log
cmpfile Merge
private/Merge private/check.csv master.csv private/core.csv private/one.csv | tee private/check-inclusions.log
grep -Fq 'core.csv classes 180 repeated 180 new 0' private/check-inclusions.log
grep -Fq 'one.csv classes 1 repeated 1 new 0' private/check-inclusions.log
cmp private/check.csv master.csv
python3 -B four.py >private/rebuilt.txt
cmp private/rebuilt.txt single.txt
python3 -B both.py
python3 -B compare.py
python3 -B measures.py master.csv
echo "All short replay checks passed."
