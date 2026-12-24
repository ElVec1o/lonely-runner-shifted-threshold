#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""scan.py: fail if any Lean source of this repository contains sorry, native_decide, ofReduceBool, skipKernelTC or an
added axiom (comments and string literals are ignored)."""
import glob, os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))

def strip_comments(s):
    out, i, depth, n = [], 0, 0, len(s)
    tok = re.compile(r'/-|-/|--|"|\n')
    while i < n:
        m = tok.search(s, i)
        if not m:
            if not depth:
                out.append(s[i:])
            break
        if not depth:
            out.append(s[i:m.start()])
        t, i = m[0], m.end()
        if t == "/-":
            depth += 1
        elif t == "-/" and depth:
            depth -= 1
        elif depth:
            pass
        elif t == "--":
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif t == '"':
            while i < n and s[i] != '"':
                i += 2 if s[i] == "\\" else 1
            i += 1
        else:
            out.append(t)
    return "".join(out)

bad = re.compile(r"\bsorry\b|\bsorryAx\b|\bnative_decide\b|\bofReduceBool\b|skipKernelTC|^\s*(?:private\s+|protected\s+)?axiom\s", re.M)
files = sorted(glob.glob(os.path.join(ROOT, "lean", "LRSpectrumFull", "**", "*.lean"), recursive=True)) + [os.path.join(ROOT, "lean", "LRSpectrumFull.lean")]
if len(files) != 13:
    print("FAIL: expected 13 Lean source files (12 modules and the root module), found %d" % len(files)); sys.exit(1)
hits = [(os.path.relpath(f, ROOT), m[0].strip()) for f in files for m in bad.finditer(strip_comments(open(f, encoding="utf-8").read()))]
if hits:
    print("FAIL: forbidden tokens:", hits); sys.exit(1)
print("scan: %d Lean source files, no sorry / native_decide / ofReduceBool / skipKernelTC / added axiom" % len(files))
