"""B2.json and the graph the Lean development calls the released depth-two graph (vertexNames and edges in
lean/FractionalPlanar/Recursion/Data.lean) must be the same graph, name by name and edge by edge.
Usage: python check_same_graph.py [B2.json [Data.lean]]    (exit 0 when they are)"""
import limits  # noqa
import json, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def listed(text, name):
    """The text of one list in Data.lean, from its definition to the closing bracket."""
    m = re.search(rf"def {name}\b[^=]*:=\s*\[(.*?)\]", text, re.S)
    return m.group(1) if m else ""


g = json.load(open(sys.argv[1] if len(sys.argv) > 1 else HERE / "B2.json"))
lean = Path(sys.argv[2] if len(sys.argv) > 2 else HERE.parents[1] / "lean/FractionalPlanar/Recursion/Data.lean").read_text(encoding="utf-8")
names = re.findall(r'"([^"]+)"', listed(lean, "vertexNames"))
pairs = [(int(u), int(v)) for u, v in re.findall(r"\((\d+)\s*,\s*(\d+)\)", listed(lean, "edges"))]
edges = {frozenset((names[u], names[v])) for u, v in pairs if u < len(names) and v < len(names)}
same_names = len(names) == len(set(names)) and sorted(names) == sorted(g["vertices"])
same_edges = len(pairs) == len(edges) == len(g["edges"]) and edges == {frozenset(e) for e in g["edges"]}
print(f"Data.lean: {len(names)} vertices, {len(pairs)} edges; B2.json: {len(g['vertices'])} vertices, {len(g['edges'])} edges")
print("  THE SAME GRAPH" if same_names and same_edges and names else "  NOT THE SAME GRAPH")
sys.exit(0 if same_names and same_edges and names else 1)
