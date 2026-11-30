"""Standalone check of the attaining independent set of B_2 (weight 88 under W_2). Exits 0 only when the set is a
subset of the vertices, independent, and of weight exactly 88; otherwise 1."""
import limits  # noqa
import json, sys
WEIGHT = 88
g = json.load(open("B2.json")); I = set(json.load(open("attaining_B2.json")))
indep = not any(u in I and v in I for u, v in g["edges"])
subset = I <= set(g["vertices"])
weight = sum(g["weights"][v] for v in I) if subset else None
print(f"B_2 attaining set: |I|={len(I)} subset of V: {subset} independent: {indep} weight: {weight}")
ok = subset and indep and weight == WEIGHT
print(f"  ATTAINING SET VALID (weight {WEIGHT})" if ok else f"  ATTAINING SET INVALID (needs a subset of V, independent, weight {WEIGHT})")
sys.exit(0 if ok else 1)
