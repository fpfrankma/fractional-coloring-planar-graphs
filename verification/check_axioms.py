"""Read the output of `lake env lean CheckAxioms.lean`: both headline claims must be there and rest on nothing but Lean's
three standard axioms. A `sorry`, an axiom of our own or `native_decide` would show up as another name.
Usage: python check_axioms.py OUTPUT.txt"""
import re, sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
CLAIMS = ["FractionalPlanar.Recursion.claim_C4", "FractionalPlanar.Recursion.claim_C5"]

text = open(sys.argv[1], encoding="utf-8").read(); ok = True
for claim in CLAIMS:
    if f"'{claim}' does not depend on any axioms" in text:
        print(f"{claim}: no axioms"); continue
    m = re.search(re.escape(f"'{claim}' depends on axioms:") + r"\s*\[(.*?)\]", text, re.S)
    used = {name.strip() for name in m.group(1).split(",")} if m else None
    more = sorted(used - STANDARD) if used is not None else None
    print(f"{claim}: " + ("NOT IN THE OUTPUT" if used is None else f"OTHER AXIOMS {more}" if more else "standard axioms only"))
    ok &= used is not None and not more
sys.exit(0 if ok else 1)
