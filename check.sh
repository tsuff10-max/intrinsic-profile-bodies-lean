#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=IntrinsicBodiesV3.lean
runner=(lake env lean)
if [[ ${1:-} == --preconfigured ]]; then runner=(lean); fi
"${runner[@]}" --version
sha256sum "$src"
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx' "$src"; then exit 1; fi
log=$(mktemp)
trap 'rm -f "$log"' EXIT
"${runner[@]}" -j2 -DwarningAsError=true "$src" 2>&1 | tee "$log"
count=$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")
[[ $count == 16 && $(wc -l < "$log") == 16 ]]
echo "PASS. Lean exit code 0. All 16 dependency checks passed."
