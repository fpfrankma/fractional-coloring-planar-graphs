"""Second, structure-blind implementation: exact maximum-weight independent set of a flat weighted graph by
max-plus bucket elimination (greedy min-degree order), with traceback to an attaining independent set.
Knows nothing about the recursion; reads only vertices/edges/weights from the JSON.
Exits 0 only when the traceback is an independent set attaining the computed maximum and, with --expect, the total
and maximum weights are the two given numbers. A solver that finds too little is caught only by the second.
Usage: python mwis_flat.py B2.json [out_attaining_set.json] [--expect TOTAL MAXIMUM]"""
import limits  # noqa
import json, sys
from collections import defaultdict
from itertools import product

NEG = float("-inf")


def solve(V, E, W):
    nbr = defaultdict(set)
    for u, v in E: nbr[u].add(v); nbr[v].add(u)
    factors = [((v,), {(0,): 0, (1,): W[v]}) for v in V]
    factors += [((u, v), {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): NEG}) for u, v in E]
    inter = {v: set(nbr[v]) for v in V}
    alive = set(V); trace = []; width = 0
    while alive:
        v = min(alive, key=lambda u: (len(inter[u]), u))
        mine = [f for f in factors if v in f[0]]; factors = [f for f in factors if v not in f[0]]
        scope = tuple(sorted({u for s, _ in mine for u in s} - {v})); width = max(width, len(scope))
        table, arg = {}, {}
        for asg in product((0, 1), repeat=len(scope)):
            env = dict(zip(scope, asg)); best, bx = NEG, 0
            for xv in (0, 1):
                env[v] = xv
                val = sum(t[tuple(env[u] for u in s)] for s, t in mine)
                if val > best: best, bx = val, xv
            table[asg] = best; arg[asg] = bx
        factors.append((scope, table)); trace.append((v, scope, arg))
        for a in inter[v]:
            inter[a] |= inter[v] - {a}; inter[a].discard(v)
        alive.discard(v); del inter[v]
    opt = sum(t[()] for s, t in factors)
    val = {}
    for v, scope, arg in reversed(trace):
        val[v] = arg[tuple(val[u] for u in scope)]
    return opt, {v for v in V if val[v]}, width


if __name__ == "__main__":
    args = sys.argv[1:]; expect = None
    if "--expect" in args:
        i = args.index("--expect"); expect = tuple(int(x) for x in args[i + 1:i + 3]); del args[i:i + 3]
        if len(expect) != 2:
            sys.exit("--expect needs two numbers: the total weight and the maximum independent weight")
    g = json.load(open(args[0])); V, E, W = g["vertices"], [tuple(e) for e in g["edges"]], g["weights"]
    opt, I, width = solve(V, E, W)
    indep = all(not (u in I and v in I) for u, v in E)
    total = sum(W[v] for v in V)
    print(f"B_{g['j']}: total weight {total}, max independent weight {opt} (elimination width {width})")
    print(f"  traceback set: size {len(I)}, independent={indep}, weight={sum(W[v] for v in I)}, contains x={g['x'] in I}")
    ok = indep and sum(W[v] for v in I) == opt  # the traceback must be an independent set attaining the maximum
    if not ok:
        print("  TRACEBACK INVALID: not an independent set of the maximum weight")
    if len(args) > 1 and ok:
        json.dump(sorted(I), open(args[1], "w"))
    if expect and (total, opt) != expect:
        print(f"  NOT THE PUBLISHED NUMBERS: expected total {expect[0]} and maximum {expect[1]}"); ok = False
    sys.exit(0 if ok else 1)
