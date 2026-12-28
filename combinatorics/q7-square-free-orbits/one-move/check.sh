#!/bin/bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for mod in Inputs OneMove
do
  lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker -v "$mod"
done
