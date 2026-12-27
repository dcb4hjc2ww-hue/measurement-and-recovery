#!/bin/bash
set -euo pipefail
# Run from this directory with Lean 4.33.1. No external packages needed.
export LEAN_PATH="$PWD"
lean --version
for m in Switches Inputs Compare; do
    lean -j1 -M3800 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker -v "$m"
done
