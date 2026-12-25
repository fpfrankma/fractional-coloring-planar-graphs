"""Negative tests: each checker must fail, with a nonzero exit status, on a deliberately corrupted certificate, and
pass (exit 0) on the real ones. Corrupted copies go to a temporary folder; nothing here is modified.
Usage: python negative_tests.py    (exit 0 when every case behaves)"""
import json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PY = sys.executable


def run(args, cwd, optimize=False):
    r = subprocess.run([PY, *(["-O"] if optimize else []), *args], cwd=cwd, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip().splitlines()[-1:] or [""]


def main():
    g = json.loads((HERE / "B2.json").read_text()); col = json.loads((HERE / "col_B2.json").read_text())
    att = json.loads((HERE / "attaining_B2.json").read_text())
    u, v = g["edges"][0]
    cases = []  # (name, args, files to write {name: obj}, expect_ok, optimize)
    cases += [("real certificates: graph", ["check_graph.py", "B2.json"], {}, True, False),
              ("real certificates: flat MWIS", ["mwis_flat.py", "B2.json", "--expect", "285", "88"], {}, True, False),
              ("real certificates: attaining set", ["check_attaining.py"], {}, True, False),
              ("real certificates: palette", ["check_palette.py", "B2.json", "col_B2.json", "--expect", "285/88"], {}, True, False),
              ("palette: held to a smaller number than it has", ["check_palette.py", "B2.json", "col_B2.json", "--expect", "284/88"], {}, False, False)]
    dup = json.loads(json.dumps(g)); dup["edges"].append(dup["edges"][0])
    cases.append(("graph with a duplicate edge", ["check_graph.py", "bad_graph.json"], {"bad_graph.json": dup}, False, False))
    overl = json.loads(json.dumps(col)); w0 = next(iter(overl["colouring"])); overl["colouring"][w0].append(overl["colouring"][w0][0])
    cases.append(("palette: a vertex's interval listed twice", ["check_palette.py", "B2.json", "bad_col.json"], {"bad_col.json": overl}, False, False))
    cases.append(("palette: the same, under python -O", ["check_palette.py", "B2.json", "bad_col.json"], {"bad_col.json": overl}, False, True))
    short = json.loads(json.dumps(col)); a, b = short["colouring"][w0][0]
    from fractions import Fraction as Fr
    short["colouring"][w0][0] = [a, str(Fr(a) + (Fr(b) - Fr(a)) / 2)]
    cases.append(("palette: a vertex short of measure 1", ["check_palette.py", "B2.json", "bad_col.json"], {"bad_col.json": short}, False, False))
    clash = json.loads(json.dumps(col)); clash["colouring"][str(v) if str(v) in clash["colouring"] else v] = clash["colouring"][str(u) if str(u) in clash["colouring"] else u]
    cases.append(("palette: two adjacent vertices share their colours", ["check_palette.py", "B2.json", "bad_col.json"], {"bad_col.json": clash}, False, False))
    nb = next(y for x, y in g["edges"] if x in att and y not in att) if any(x in att and y not in att for x, y in g["edges"]) \
        else next(x for x, y in g["edges"] if y in att and x not in att)
    cases.append(("attaining set with a neighbour added", ["check_attaining.py"], {"attaining_B2.json": sorted(set(att) | {nb})}, False, False))
    smaller = sorted(att)[1:]
    cases.append(("attaining set missing a vertex (weight below 88)", ["check_attaining.py"], {"attaining_B2.json": smaller}, False, False))
    flat = ["mwis_flat.py", "B2.json", "--expect", "285", "88"]
    heavier = json.loads(json.dumps(g)); heavier["weights"][att[0]] += 1
    cases.append(("flat MWIS: one weight raised by 1", flat, {"B2.json": heavier}, False, False))
    fewer = json.loads(json.dumps(g)); fewer["edges"] = [e for e in fewer["edges"] if nb not in e]
    cases.append(("flat MWIS: one vertex cut loose, same total weight", flat, {"B2.json": fewer}, False, False))
    source = (HERE / "mwis_flat.py").read_text(encoding="utf-8"); lazy = source.replace("for xv in (0, 1):", "for xv in (0,):")
    if lazy == source:
        sys.exit("negative_tests.py: the line to break in mwis_flat.py is gone")
    cases.append(("flat MWIS: a solver that never takes a vertex", flat, {"mwis_flat.py": lazy}, False, False))
    bad = 0
    for name, args, files, expect_ok, optimize in cases:
        with tempfile.TemporaryDirectory() as d:
            for f in HERE.glob("*"):
                if f.is_file():
                    shutil.copy(f, d)
            for fname, obj in files.items():
                Path(d, fname).write_text(obj if isinstance(obj, str) else json.dumps(obj), encoding="utf-8")
            code, last = run(args, d, optimize)
        good = (code == 0) == expect_ok
        bad += not good
        print(f"{'ok  ' if good else 'FAIL'} {name}: exit {code} ({last[0][:90]})")
    print("all cases behave" if not bad else f"{bad} case(s) misbehave")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
