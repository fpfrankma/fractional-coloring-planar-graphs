"""Standalone check of the attaining independent set of B_2 (weight 88 under W_2)."""
import limits  # noqa
import json
g = json.load(open("B2.json")); I = set(json.load(open("attaining_B2.json")))
indep = not any(u in I and v in I for u, v in g["edges"])
print(f"B_2 attaining set: |I|={len(I)} subset of V: {I <= set(g['vertices'])} independent: {indep} "
      f"weight: {sum(g['weights'][v] for v in I)}")
