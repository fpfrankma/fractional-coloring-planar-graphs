"""Independent checker for a fractional colouring given as rational interval unions in [0, r).
Cuts [0, r) at every endpoint into elementary atoms.  For each atom, the set of vertices whose palette
contains it must be independent in the graph (checked against the graph JSON's edge list); each vertex's
atoms must have total length exactly 1; atom lengths sum to r.  This is exactly a feasible solution of the
fractional-colouring LP (independent sets with rational weights summing to r), hence chi_f <= r.
Exits 0 only when the palette is valid; any failed check exits 1 (none of them is an assert, so `python -O`
can't skip one).
Usage: python check_palette.py GRAPH.json COLOURING.json"""
import limits  # noqa
import json, sys
from bisect import bisect_left
from fractions import Fraction as Fr
from math import lcm


def fail(why):
    print("  PALETTE INVALID:", why)
    sys.exit(1)


g = json.load(open(sys.argv[1])); c = json.load(open(sys.argv[2]))
r = Fr(c["r"]); col = {v: [(Fr(a), Fr(b)) for a, b in S] for v, S in c["colouring"].items()}
if set(col) != set(g["vertices"]):
    fail("vertex sets differ")
cuts = sorted({Fr(0), r} | {t for S in col.values() for iv in S for t in iv})
if not (cuts[0] == 0 and cuts[-1] == r):
    fail("palette outside [0, r)")
natoms = len(cuts) - 1; length = [cuts[i + 1] - cuts[i] for i in range(natoms)]
members = [set() for _ in range(natoms)]; measure_ok = True
for v, S in col.items():
    tot = Fr(0)
    for a, b in S:
        if not a < b:
            fail(f"{v}: empty or reversed interval [{a}, {b})")
        for i in range(bisect_left(cuts, a), bisect_left(cuts, b)):
            if v in members[i]:
                fail(f"{v}: overlapping own intervals")
            members[i].add(v); tot += length[i]
    if tot != 1:
        measure_ok = False; print("  measure != 1 at", v, tot)
A = {v: set() for v in col}
for u, v in g["edges"]: A[u].add(v); A[v].add(u)
bad = [(i, u) for i, m in enumerate(members) for u in m if A[u] & m]
sum_ok = sum(length) == r
ok = measure_ok and not bad and sum_ok
Q = lcm(*[l.denominator for l in length])
print(f"B_{g['j']}: r = {r}; {len(col)} vertices; {natoms} weighted colour classes; every class independent: "
      f"{not bad}; every vertex measure 1: {measure_ok}; weights sum to r: {sum_ok}")
print(f"  equivalent integer form: {r * Q}:{Q} colouring (lcm of class weights' denominators = {Q})")
if not ok:
    fail(f"dependent classes {bad[:5]}" if bad else "a vertex's measure isn't 1" if not measure_ok else "weights don't sum to r")
if "--expect" in sys.argv and r != Fr(sys.argv[sys.argv.index("--expect") + 1]):
    fail(f"the total measure is {r}, not the published {sys.argv[-1]}")
print("  PALETTE VALID => chi_f <=", r)
