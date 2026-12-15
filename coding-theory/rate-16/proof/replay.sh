#!/bin/bash
set -eu
cd "$(dirname "$0")"
python3 Example.py | diff - Example.log
echo 'Slope enumeration matches the transcript.'
dir=$(mktemp -d)
printf 'Isolated build in %s\n' "$dir"
cp ./*.lean "$dir"
cd "$dir"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version
for m in Twist Witness Parabola Endpoint Cover Overlap Spanning Triangle Decision Families Charging FiveCover Density Tangents Bridge; do
    lean -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || {
        cat "$m.log"
        exit 1
    }
    cat "$m.log"
    if grep -qE 'sorryAx|native_decide|ofReduceBool' "$m.log"; then exit 1; fi
done
echo 'Fifteen Lean modules compiled successfully.'
