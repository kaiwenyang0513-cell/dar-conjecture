#!/bin/sh
# Build the pinned project and inspect the named proof dependencies.
set -eu
cd "$(dirname "$0")"
cache=no
full=no
for flag in "$@"; do
  case "$flag" in
    --cache) cache=yes ;;
    --full) full=yes ;;
    *) echo 'Usage: sh verify.sh [--cache] [--full]' >&2; exit 2 ;;
  esac
done
export LEAN_ABORT_ON_PANIC=1
logs=$(mktemp -d 'verification-XXXXXX')
echo "Verification logs in $logs"
run() {
  label=$1
  shift
  printf '%s\n' "$label"
  if "$@" >"$logs/$label.log" 2>&1; then
    tail -n 2 "$logs/$label.log"
    printf '%s  0\n' "$label" >>"$logs/results.txt"
  else
    status=$?
    tail -n 45 "$logs/$label.log" >&2
    printf '%s  %s\n' "$label" "$status" >>"$logs/results.txt"
    exit "$status"
  fi
}
run toolchain lean --version
if [ "$cache" = yes ]; then
  modules=$(awk '/^public import Mathlib\./ {print $3}' Paper/*.lean | LC_ALL=C sort -u)
  run cache lake exe cache get $modules
fi
run build lake build Paper
run axioms lake env lean Audit.lean
roots=$(awk '/^#print axioms / {print $3}' Audit.lean)
test -n "$roots"
# Lean may wrap longer lists of dependencies across several lines.
awk '/^ / {line=line $0; next} NR>1 {print line} {line=$0} END {print line}' \
  "$logs/axioms.log" > "$logs/axioms-unwrapped.txt"
for root in $roots; do
  grep -Fx "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/axioms-unwrapped.txt" > /dev/null ||
    { echo "Inspect the axiom report for $root" >&2; exit 1; }
done
echo 'All listed results passed the axiom checks.'
if [ "$full" = no ]; then exit 0; fi
run replay lake env env LEAN_NUM_THREADS=1 leanchecker --verbose Paper
lake env leanexport Paper -- $roots >"$logs/paper.ndjson"
test -s "$logs/paper.ndjson"
echo 'export  0' >>"$logs/results.txt"
cat >"$logs/nanoda.json" <<EOF
{
  "export_file_path": "$logs/paper.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "unsafe_permit_all_axioms": false,
  "nat_extension": true, "string_extension": true,
  "pp_to_stdout": true, "pp_declars": ["Paper.dar_A", "Paper.dar_B", "Paper.dar_C", "Paper.dar_stability", "Paper.dar_even_sharp"],
  "pp_options": {"proofs": false, "universes": false, "width": 96},
  "print_success_message": true
}
EOF
run leanchecker lake env leanchecker --from-export "$logs/paper.ndjson"
run paranoid lake env leanchecker-paranoid --from-export "$logs/paper.ndjson"
run lean4lean lake env lean4lean --import "$logs/paper.ndjson"
run nanoda lake env nanoda_bin "$logs/nanoda.json"
run ron lake env con-ron --verified --jobs=4 --progress=10000 "$logs/paper.ndjson"
run leche lake env con-leche --verified --jobs=3 --progress=10000 "$logs/paper.ndjson"
echo 'Replay and all six proof-term checks passed.'
