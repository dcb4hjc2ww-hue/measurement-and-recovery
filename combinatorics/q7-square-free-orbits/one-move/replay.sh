#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B OneMove.py
python3 -B Certificate.py
if [ "$#" -gt 0 ]; then
  work="$1"
  mkdir "$work"
else
  work="$(mktemp -d)"
  trap 'rm -rf -- "$work"' EXIT
fi
cp -R data Routes.py Replay.py "$work/"
python3 -B "$work/Routes.py"
python3 -B "$work/Replay.py" "$work/paths"
cmp paths/reachability.csv "$work/paths/reachability.csv"
echo 'Verified every entry of paths/reachability.csv.'
