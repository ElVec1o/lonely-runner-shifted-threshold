#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Build the modules of one set ONE target per `lake build`, in dependency order. A target is built only after everything it
# imports has been built by an earlier line of the list. The sets are the files scripts/ci/modules_SET.txt:
#   core      the twelve modules of version 1.0.x (five copied from the archive, seven of this repository)
#   twosided  the twelve plus the four modules ShiftedHardness2.* (two-sided gap)
#   npc       the 70 modules of np plus the 23 modules added in version 1.2.0 (ShiftedNP.PolyRed5 to PolyRed15, Complete, and the archive
#             modules CxGap*, LonelyNPGap*, LonelyNPWide they import), 93 modules
#   np        the twelve plus the modules ShiftedNP.* (NP membership, set-level correctness) and CookSAT.* (3-SAT is NPtm-hard),
#             with the archive modules they import (CL*, Cx*, Karp*, TM2*, NPComplete)
# usage: scripts/ci/build.sh SET      (from the repository root, after scripts/ci/setup.sh)
set -eo pipefail
export PATH="$HOME/.elan/bin:$PATH"
SET="${1:?usage: build.sh core|twosided|np|npc}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LIST="$ROOT/scripts/ci/modules_$SET.txt"
test -f "$LIST"
TOTAL=$(grep -c . "$LIST")
mkdir -p "$ROOT/out/logs"
cd "$ROOT/lean"
n=0
while read -r M; do
  [ -n "$M" ] || continue
  n=$((n+1)); echo "[$n/$TOTAL] $M start $(date -u +%T)"
  if ! /usr/bin/time -f '%e %M' -o "$ROOT/out/time.txt" lake build "$M" > "$ROOT/out/logs/$M.log" 2>&1; then
    tail -n 60 "$ROOT/out/logs/$M.log"; cat "$ROOT/out/time.txt"; echo "BUILD FAIL $M"; exit 1
  fi
  read -r secs kb < "$ROOT/out/time.txt"
  echo "[$n/$TOTAL] $M ok wall=${secs}s peak=$((kb/1024))MB"
  grep -E 'error|sorry' "$ROOT/out/logs/$M.log" | head -5 || true
done < "$LIST"
echo "BUILD PASS ($TOTAL modules, set $SET)"
