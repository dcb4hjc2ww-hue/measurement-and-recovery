#!/usr/bin/env bash
# Replay the Lean result, check the witness and optionally run both censuses.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--search" ) ]]; then
  echo 'usage: bash check.sh [--search]' >&2
  exit 2
fi
lake build Question53
lake env leanchecker -v Question53
if [[ $# -eq 1 ]]; then
  tmp=$(mktemp -d)
  trap 'rm -f "$tmp/census" "$tmp/certificates.txt"; rmdir "$tmp"' EXIT
  "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra census.cpp -o "$tmp/census"
  "$tmp/census" > "$tmp/certificates.txt"
  python3 -B verify.py "$tmp/certificates.txt"
else
  python3 -B verify.py
fi
