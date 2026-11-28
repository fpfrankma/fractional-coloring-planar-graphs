"""Independent checker for a fractional colouring given as rational interval unions in [0, r).
Cuts [0, r) at every endpoint into elementary atoms.  For each atom, the set of vertices whose palette
contains it must be independent in the graph (checked against the graph JSON's edge list); each vertex's
atoms must have total length exactly 1; atom lengths sum to r.  This is exactly a feasible solution of the
fractional-colouring LP (independent sets with rational weights summing to r), hence chi_f <= r.
Usage: python check_palette.py GRAPH.json COLOURING.json"""
import limits  # noqa
import json, sys
from bisect import bisect_left
from fractions import Fraction as Fr
from math import lcm

g = json.load(open(sys.argv[1])); c = json.load(open(sys.argv[2]))
r = Fr(c["r"]); col = {v: [(Fr(a), Fr(b)) for a, b in S] for v, S in c["colouring"].items()}
assert set(col) == set(g["vertices"]), "vertex sets differ"
cuts = sorted({Fr(0), r} | {t for S in col.values() for iv in S for t in iv})
assert cuts[0] == 0 and cuts[-1] == r, "palette outside [0, r)"
natoms = len(cuts) - 1; length = [cuts[i + 1] - cuts[i] for i in range(natoms)]
members = [set() for _ in range(natoms)]; ok = True
for v, S in col.items():
    tot = Fr(0)
    for a, b in S:
        assert a < b
        for i in range(bisect_left(cuts, a), bisect_left(cuts, b)):
            assert v not in members[i], f"{v}: overlapping own intervals"
            members[i].add(v); tot += length[i]
    if tot != 1: ok = False; print("  measure != 1 at", v, tot)
A = {v: set() for v in col}
for u, v in g["edges"]: A[u].add(v); A[v].add(u)
bad = [(i, u) for i, m in enumerate(members) for u in m if A[u] & m]
ok &= not bad and sum(length) == r
Q = lcm(*[l.denominator for l in length])
print(f"B_{g['j']}: r = {r}; {len(col)} vertices; {natoms} weighted colour classes; every class independent: "
      f"{not bad}; every vertex measure 1: {ok or bool(bad)}; weights sum to r: {sum(length) == r}")
print(f"  equivalent integer form: {r * Q}:{Q} colouring (lcm of class weights' denominators = {Q})")
print("  PALETTE VALID => chi_f <=", r) if ok else print("  PALETTE INVALID", bad[:5])
