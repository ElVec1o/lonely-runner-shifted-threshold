#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Print the axioms of the key theorems of one set (core, twosided, np) and fail unless they are standard.
# usage: scripts/ci/audit.sh SET      (from the repository root, after scripts/ci/build.sh SET)
set -eo pipefail
export PATH="$HOME/.elan/bin:$PATH"
SET="${1:?usage: audit.sh core|twosided|np|npc}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
mkdir -p "$ROOT/out"
python3 "$ROOT/scripts/ci/axioms.py" --list "$SET" > "$ROOT/out/Axioms.lean"
cd "$ROOT/lean"
LEAN_PATH="$PWD/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)" "$(lake env which lean)" ../out/Axioms.lean | tee ../out/axioms.txt
python3 "$ROOT/scripts/ci/axioms.py" "$SET" ../out/axioms.txt
