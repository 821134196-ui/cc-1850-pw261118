#!/bin/sh
# Run the executable checker: crash injection, publication boundary,
# temp-file replay, negative controls, extraction cross-check, benchmark.
# Run from the repository root:  sh scripts/run-checks.sh [KEYS]
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
KEYS=${1:-500000}
cd "$ROOT/ocaml"

./checker check
./checker bench "$KEYS"
./extract_check
./vercheck
./file_suite
