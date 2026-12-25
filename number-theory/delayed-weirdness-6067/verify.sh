#!/bin/sh
# Replay locally. No source fetch, installation, or editor integration.
set -eu
cd "$(dirname "$0")"
[ -d .lake/packages/mathlib/.lake/build/lib/lean ] || {
  echo "A built copy of the pinned Mathlib is required. See README.md." >&2
  exit 2
}
if [ "$(lean --version | cut -d ' ' -f3 | tr -d ',')" != "4.36.0" ]; then
  echo "Expected Lean 4.36.0. See lean-toolchain." >&2
  exit 3
fi
lean --version
python3 -B verify_files.py
# The dependency order is explicit. Exclude the working directory and ambient LEAN_PATH.
out="$(mktemp -d "$PWD/.proof-replay.XXXXXX")"
LEAN_PATH=$out
for r in .lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$PWD/$r"
done
export LEAN_PATH
export LEAN_NUM_THREADS=2
prefix="$(lean --print-prefix)"
for m in PrimePowerLifts WeirdInterval DelayedArithmetic DelayedWitness DelayedFailure Seventy; do
  echo "Checking $m"
  "$prefix/bin/lean" -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false \
     -DwarningAsError=true -o "$out/$m.olean" "$m.lean" > "$out/$m.log"
  cat "$out/$m.log"
  "$prefix/bin/leanchecker" --verbose "$m" > "$out/$m.kernel" 2>&1 || {
    cat "$out/$m.kernel" >&2
    exit 4
  }
  grep -F "replaying $m" "$out/$m.kernel"
done
grep -F "'Delayed.unbounded_first_failure' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/DelayedFailure.log" >/dev/null
echo 'The complete theorem passed Lean kernel replay.'
python3 -B delay_certificate.py
if [ "$#" = 1 ] && [ "$1" = "--independent" ]; then
  "$prefix/bin/leanexport" DelayedFailure -- Delayed.unbounded_first_failure > "$out/theorem.ndjson"
  "$prefix/bin/con-ron" --verified --jobs=1 "$out/theorem.ndjson"
elif [ "$#" != 0 ]; then
  echo 'Usage: sh verify.sh [--independent]' >&2
  exit 2
fi
echo "Replay artifacts remain in $out"
