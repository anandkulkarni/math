#!/bin/sh
# Run from any directory. All generated files are temporary.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
compare() {
    log=$1
    shift
    echo "Checking $*"
    "$@" > "$tmp/actual"
    diff -u "$log" "$tmp/actual"
}
(
    cd StripSwitch
    compare checks.txt python3 switchcheck.py
    compare examples.txt python3 examples.py 25000
    compare packing.txt python3 test_packing.py
    compare grid4.txt python3 grid4.py
    cd companion
    compare checks.txt python3 armscheck.py
    compare bounds.txt python3 limits.py
    compare uniform.txt python3 uniform.py
)
(
    cd Lattice
    "${CXX:-clang++}" -std=c++17 -O3 Pivot.cpp -o "$tmp/forward"
    "${CXX:-clang++}" -std=c++17 -O3 CheckPivot.cpp -o "$tmp/backward"
    compare pivot.txt "$tmp/forward" 42
    compare back.txt "$tmp/backward"
    head -n 35 pivot.txt > "$tmp/first35"
    diff -u back.txt "$tmp/first35"
)
echo 'Packing and lattice checks matched.'
