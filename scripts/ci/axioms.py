#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""axioms.py FILE: FILE is the output of `lean` on out/Axioms.lean. Fail unless every required theorem has an axiom line
whose axioms are among propext, Classical.choice, Quot.sound (sorryAx or anything else fails), and no `error` appears."""
import re, sys

REQUIRED = ["pol_wit", "pol_cover", "pol_isML", "pol_robust_8", "poliakova_counterexample", "shS_yes", "shS_no",
            "shS_exact", "cnf_sat_iff", "cnf_shifted", "cnf_shifted_card", "cnf_shifted_exists"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
if re.search(r"\berror\b", text):
    print("FAIL: the Lean output contains an error"); sys.exit(1)
if "sorryAx" in text:
    print("FAIL: sorryAx appears"); sys.exit(1)
found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[(.*?)\]", text, re.S):
    found[m.group(1)] = {a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()}
for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    found[m.group(1)] = set()
bad = False
for r in REQUIRED:
    name = "ShiftedHardness." + r
    if name not in found:
        print("FAIL: no axiom line for", name); bad = True
    elif not found[name] <= ALLOWED:
        print("FAIL:", name, "uses", sorted(found[name] - ALLOWED)); bad = True
    else:
        print("ok:", name, sorted(found[name]))
sys.exit(1 if bad else 0)
