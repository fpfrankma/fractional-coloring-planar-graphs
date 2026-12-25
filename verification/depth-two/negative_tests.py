"""Negative tests: each checker must fail, with a nonzero exit status and for the reason the case is about, on a
deliberately corrupted certificate, and pass (exit 0) on the real ones. Every case runs twice, the second time with
`python -O`, which skips assert statements. Corrupted copies go to a temporary folder; nothing here is modified.
Usage: python negative_tests.py    (exit 0 when every case behaves)"""
import json, shutil, subprocess, sys, tempfile
from copy import deepcopy
from fractions import Fraction as Fr
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
PY = sys.executable


def run(args, cwd, optimize=False):
    r = subprocess.run([PY, *(["-O"] if optimize else []), *args], cwd=cwd, capture_output=True, text=True)
    lines = [line.strip() for line in (r.stdout + r.stderr).splitlines()]
    return r.returncode, [line for line in lines if line and not line.startswith("[limits]")]  # that footer is no verdict


def subdivided(n, x, a, missing=()):
    """The complete graph on n vertices with a new vertex in the middle of every edge (so it has no four-cycle),
    without the edges in `missing`, as a graph file."""
    V = [str(i) for i in range(n)]; E = []
    for u, v in combinations(V, 2):
        if (u, v) not in missing:
            V.append(f"s{u}{v}"); E += [[u, V[-1]], [V[-1], v]]
    return {"j": 0, "vertices": V, "edges": E, "x": x, "a": a}


def main():
    g = json.loads((HERE / "B2.json").read_text()); col = json.loads((HERE / "col_B2.json").read_text())
    att = json.loads((HERE / "attaining_B2.json").read_text()); weight = g["weights"]
    graph = ["check_graph.py", "B2.json", "--expect", "218", "411"]
    flat = ["mwis_flat.py", "B2.json", "--expect", "285", "88"]
    palette = ["check_palette.py", "B2.json", "col_B2.json", "--expect", "285/88"]
    cases = [  # (name, args, files to write {name: object or text}, a text the output must hold, expected to pass)
        ("real certificates: graph", graph, {}, "ALL STRUCTURAL CHECKS PASS", True),
        ("real certificates: flat MWIS", flat, {}, "total weight 285, max independent weight 88", True),
        ("real certificates: attaining set", ["check_attaining.py"], {}, "ATTAINING SET VALID", True),
        ("real certificates: palette", palette, {}, "PALETTE VALID", True)]

    def bad(name, args, files, says):
        cases.append((name, args, files, says, False))

    def bad_graph(name, h, says, args=("check_graph.py", "B2.json")):
        bad("graph: " + name, list(args), {"B2.json": h}, says)

    def with_edge(u, v):
        return {**g, "edges": g["edges"] + [[u, v]]}
    bad_graph("an edge listed twice", with_edge(*g["edges"][0]), "duplicate edges=1")
    bad_graph("a loop", with_edge(g["a"], g["a"]), "loops=1")
    bad_graph("one more edge, which closes a four-cycle and breaks nothing else", with_edge("BD2_BD4w", "BD2_a"), "C4 witness (common-neighbour pairs): (")
    bad_graph("not planar", subdivided(5, "0", "1"), "G planar: (False")
    bad_graph("x and a on no common face", subdivided(5, "0", "1", missing=[("0", "1")]), "cofacial in a plane embedding: (False")
    k4 = subdivided(4, "x", "1"); k4["vertices"].append("x"); k4["edges"].append(["x", "0"])
    bad_graph("G-x not outerplanar and nothing else wrong", k4, "G-x outerplanar: (False")
    apex = json.loads(json.dumps(k4).replace('"3"', '"~APEX"'))
    bad_graph("the same, with a vertex named like the checker's own", apex, "VERTEX LIST INVALID")
    bad_graph("x and a at distance 2", {"j": 0, "vertices": ["x", "p", "a"], "edges": [["x", "p"], ["p", "a"]], "x": "x", "a": "a"}, "dist(x,a)=2")
    loose = {**g, "vertices": g["vertices"] + ["z"], "weights": {**weight, "z": 0}}
    bad_graph("a loose vertex", loose, "connected=False")
    bad_graph("a vertex listed twice", {**g, "vertices": g["vertices"] + [g["a"]]}, "VERTEX LIST INVALID")
    twig = {**g, "vertices": g["vertices"] + ["z"], "edges": g["edges"] + [["z", g["a"]]]}
    bad_graph("sound, but not the published size", twig, "NOT THE PUBLISHED SIZE", graph)

    def bad_palette(name, change, says, args=("check_palette.py", "B2.json", "col_B2.json")):
        c = deepcopy(col); change(c["colouring"]); bad("palette: " + name, list(args), {"col_B2.json": c}, says)
    w0 = next(iter(col["colouring"])); u, v = g["edges"][0]

    def half_twice(c):
        """Half of w0's colours, listed twice: the lengths still add up to 1."""
        half, left = [], Fr(1, 2)
        for lo, hi in c[w0]:
            size = min(Fr(hi) - Fr(lo), left); left -= size
            if size:
                half.append([lo, str(Fr(lo) + size)])
        c[w0] = half + half

    def shorter(c):
        lo, hi = c[w0][0]; c[w0][0] = [lo, str((Fr(lo) + Fr(hi)) / 2)]
    bad_palette("half of a vertex's colours listed twice", half_twice, "overlapping own intervals")
    bad_palette("a vertex short of measure 1", shorter, "a vertex's measure isn't 1")
    bad_palette("two adjacent vertices share their colours", lambda c: c.update({v: c[u]}), "dependent classes")
    bad_palette("a vertex left out", lambda c: c.pop(w0), "vertex sets differ")
    bad_palette("held to a smaller number than it has", lambda c: None, "not the published 284/88", [*palette[:-1], "284/88"])

    adjacent = {frozenset(e) for e in g["edges"]}
    # Swap one member for a vertex of the same weight that has a neighbour in the set: only independence is lost.
    swapped = next(sorted((set(att) - {out}) | {new}) for out in sorted(att) for new in sorted(set(g["vertices"]) - set(att))
                   if weight[new] == weight[out] and any(frozenset((new, w)) in adjacent for w in att if w != out))
    bad("attaining set: right weight, two adjacent members", ["check_attaining.py"], {"attaining_B2.json": swapped}, "independent: False weight: 88")
    bad("attaining set: a member missing", ["check_attaining.py"], {"attaining_B2.json": sorted(att)[1:]}, "independent: True weight: 8")
    bad("attaining set: a name that is no vertex", ["check_attaining.py"], {"attaining_B2.json": sorted(att)[1:] + ["z"]}, "subset of V: False")

    bad("flat MWIS: one weight raised by 1", flat, {"B2.json": {**g, "weights": {**weight, att[0]: weight[att[0]] + 1}}}, "NOT THE PUBLISHED NUMBERS")
    nb = next(new for new in g["vertices"] if new not in att and any(frozenset((new, w)) in adjacent for w in att))
    bad("flat MWIS: one vertex cut loose, same total weight", flat, {"B2.json": {**g, "edges": [e for e in g["edges"] if nb not in e]}}, "NOT THE PUBLISHED NUMBERS")
    source = (HERE / "mwis_flat.py").read_text(encoding="utf-8"); lazy = source.replace("for xv in (0, 1):", "for xv in (0,):")
    if lazy == source:
        sys.exit("negative_tests.py: the line to break in mwis_flat.py is gone")
    bad("flat MWIS: a solver that never takes a vertex", flat, {"mwis_flat.py": lazy}, "NOT THE PUBLISHED NUMBERS")

    wrong = 0
    for name, args, files, says, passes in cases:
        with tempfile.TemporaryDirectory() as d:
            for f in HERE.glob("*"):
                if f.is_file():
                    shutil.copy(f, d)
            for fname, obj in files.items():
                Path(d, fname).write_text(obj if isinstance(obj, str) else json.dumps(obj), encoding="utf-8")
            for optimize in (False, True):
                code, lines = run(args, d, optimize)
                told = next((line for line in lines if says in line), None)
                good = (code == 0) == passes and told is not None
                wrong += not good
                print(f"{'ok  ' if good else 'FAIL'} {name}{' (python -O)' if optimize else ''}: exit {code}"
                      f" ({(told or 'expected: ' + says + '; got: ' + ' / '.join(lines[-3:]))[:300 if not good else 110]})")
    print(f"all {len(cases)} cases behave, with and without python -O" if not wrong else f"{wrong} run(s) misbehave")
    return 0 if not wrong else 1


if __name__ == "__main__":
    sys.exit(main())
