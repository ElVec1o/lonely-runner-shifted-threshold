#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Build the twelve modules (five copied from the archive, seven of this repository) ONE target per `lake build`, in
# dependency order. A target is built only after everything it imports has been built by an earlier line of the list.
# usage: scripts/ci/build.sh      (from the repository root, after scripts/ci/setup.sh)
set -eo pipefail
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
mkdir -p "$ROOT/out/logs"
cd "$ROOT/lean"
MODULES="
LRSpectrumFull.LonelyNP
LRSpectrumFull.LonelyNPSharp
LRSpectrumFull.LonelyNPWindow
LRSpectrumFull.LonelyNPRegime
LRSpectrumFull.LonelyNPPin
LRSpectrumFull.ShiftedHardness.ShiftPol
LRSpectrumFull.ShiftedHardness.ShiftPolPin
LRSpectrumFull.ShiftedHardness.ShiftPolCover
LRSpectrumFull.ShiftedHardness.ShiftAnchorS
LRSpectrumFull.ShiftedHardness.ShiftCNFSys
LRSpectrumFull.ShiftedHardness.ShiftCNF
LRSpectrumFull.ShiftedHardness.ShiftCNFParams
"
n=0
for M in $MODULES; do
  n=$((n+1)); echo "[$n/12] $M start $(date -u +%T)"
  if ! /usr/bin/time -f '%e %M' -o "$ROOT/out/time.txt" lake build "$M" > "$ROOT/out/logs/$M.log" 2>&1; then
    cat "$ROOT/out/logs/$M.log" "$ROOT/out/time.txt"; echo "BUILD FAIL $M"; exit 1
  fi
  read -r secs kb < "$ROOT/out/time.txt"
  echo "[$n/12] $M ok wall=${secs}s peak=$((kb/1024))MB"
  grep -E 'warning|error|sorry' "$ROOT/out/logs/$M.log" | head -5 || true
done
echo "BUILD PASS (12 modules)"
