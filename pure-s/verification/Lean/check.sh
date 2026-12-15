#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -f "$build"/*.olean; rmdir "$build"' EXIT
export LEAN_PATH="$build"
lean --version
projects=(Garden Flat NoMarker Scan Copy Fifo Local Tape Bridge First Window Blocks Frames Linear GuardAll Counter SingleCounter Blind Prefix Order TwoReads Cut Balance)
for f in "${projects[@]}";do
  echo "Checking $f"
  lean -DwarningAsError=true -o "$build/$f.olean" "$f.lean"
done
echo 'All files checked.'
