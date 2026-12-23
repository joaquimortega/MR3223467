#!/usr/bin/env python3
"""Lists the names in backticks in the documents that are not declarations of the project.
Usage: python3 scripts/check_names.py FILE...   (names of Mathlib are listed too: look at them)"""
import glob, re, sys
src = "\n".join(open(f).read() for f in glob.glob("BandlimitedLipschitz/*.lean"))
decl = set(re.findall(r"(?:theorem|lemma|def|instance|abbrev)\s+([\w.'₀-₉]+)", src))
for f in sys.argv[1:]:
    names = set(re.findall(r"`([A-Za-z][\w.']*_[\w.']*)`", open(f).read()))
    print(f, sorted(n for n in names if n.removeprefix("BandLip.") not in decl))
