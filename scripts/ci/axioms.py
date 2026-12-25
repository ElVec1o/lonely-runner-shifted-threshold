#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""axioms.py SET FILE: FILE is the output of `lean` on out/Axioms.lean for the set SET (core, twosided, np, npc). Fail unless every
required theorem of the set has an axiom line whose axioms are among propext, Classical.choice, Quot.sound (sorryAx or anything
else fails), and no `error` appears. `python3 axioms.py --list SET` prints the theorem names, one per line (used by the workflow)."""
import re, sys

CORE = ["ShiftedHardness." + r for r in
        ["pol_wit", "pol_cover", "pol_isML", "pol_robust_8", "poliakova_counterexample", "shS_yes", "shS_no",
         "shS_exact", "cnf_sat_iff", "cnf_shifted", "cnf_shifted_card", "cnf_shifted_exists"]]
TWOSIDED = ["ShiftedHardness." + r for r in
            ["dist1_lip", "lonelyS_lip", "lift_dist", "lift_wit", "lift_lip", "polA0", "polShE_wit", "polShE_lip", "s2_yes",
             "s2_no", "s2_exact", "s2_isMLS", "shAnchor2_of_lift", "polE_isML", "cnf_shifted_two_sided",
             "cnf_shifted_two_sided_card", "cnf_shifted_strict", "cnf_shifted_nonstrict", "cnf_shifted_two_sided_exists"]]
NP = ["ShiftedNP." + r for r in
      ["s_endpoint", "checkS_sound", "checkS_complete", "shlonely_npTm", "shlonely1_npTm", "shList_iff",
       "shifted_np_summary", "shlonely_extends_lonely", "sat3_iff_sat3N", "ptime_normAll", "sat3_polyRed_sat3N",
       "normAll_shape", "shapeOK_to_cnf", "sat3_to_shlonely1_setlevel"]] + \
     ["LonelyCx." + r for r in
      ["exact1_iff_sat3", "ptime_exactToSat", "exact1_polyRed_sat3", "tcsp_polyRed_sat3", "sat3_npTm_hard",
       "npTm_polyRed_sat3"]]
NPC = ["ShiftedNP." + r for r in
       ["polyRed_sat3N_shlonely1", "polyRed_sat3_shlonely1", "ptime_red", "red_iff", "ptime_redF", "redF_correct",
        "runsF_correct", "okB_iff", "shlonely1_npTm_hard", "shlonely1_np_complete", "shlonely1_np_complete'",
        "shlonely1_np_complete_tm"]]
SETS = {"core": ("LRSpectrumFull.ShiftedHardness.ShiftCNFParams", CORE),
        "twosided": ("LRSpectrumFull.ShiftedHardness2.ShiftTwoSided", TWOSIDED),
        "np": ("LRSpectrumFull.ShiftedNP.PolyRed4", NP),
        "npc": ("LRSpectrumFull.ShiftedNP.Complete", NP + NPC)}
EXTRA_IMPORTS = {"np": ["LRSpectrumFull.ShiftedNP.Final", "LRSpectrumFull.CookSAT.Hard"],
                 "npc": ["LRSpectrumFull.ShiftedNP.Final", "LRSpectrumFull.CookSAT.Hard"]}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

if sys.argv[1] == "--list":
    imp, names = SETS[sys.argv[2]]
    print("\n".join(["import " + imp] + ["import " + x for x in EXTRA_IMPORTS.get(sys.argv[2], [])] +
                    ["#print axioms " + r for r in names]))
    sys.exit(0)
required = SETS[sys.argv[1]][1]
text = open(sys.argv[2], encoding="utf-8").read()
if re.search(r"\berror\b", text):
    print("FAIL: the Lean output contains an error"); sys.exit(1)
if "sorryAx" in text:
    print("FAIL: sorryAx appears"); sys.exit(1)
found = {}
for m in re.finditer(r"^'(.+?)' depends on axioms: \[(.*?)\]", text, re.S | re.M):
    found[m.group(1)] = {a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()}
for m in re.finditer(r"^'(.+?)' does not depend on any axioms", text, re.M):
    found[m.group(1)] = set()
bad = False
for name in required:
    if name not in found:
        print("FAIL: no axiom line for", name); bad = True
    elif not found[name] <= ALLOWED:
        print("FAIL:", name, "uses", sorted(found[name] - ALLOWED)); bad = True
    else:
        print("ok:", name, sorted(found[name]))
print("%s: %d of %d required theorems checked" % (sys.argv[1], len(required) - sum(1 for r in required if r not in found), len(required)))
sys.exit(1 if bad else 0)
