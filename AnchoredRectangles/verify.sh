#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for source in *.cpp; do
    name=${source%.cpp}
    echo "Checking $name"
    "${CXX:-clang++}" -std=c++17 -O3 "$source" -o "$work/program"
    "$work/program" > "$work/result"
    diff -u "$name.txt" "$work/result"
done
echo 'All compiled checks matched.'
