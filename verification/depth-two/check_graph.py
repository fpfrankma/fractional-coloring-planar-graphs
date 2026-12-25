"""Structural checks on a graph JSON from build_bj.py, using the flat edge list only.
 - simple (no loops / multi-edges)
 - no C4 subgraph (chorded or not), two methods
 - planarity of G, of (G - x) + apex (= outerplanarity of G - x), of G + xa (= x,a cofacial in some embedding)
   via an own Demoucron-Malgrange-Pertuiset embedder per block; every embedding is then re-validated as a
   certificate (each edge on exactly two face sides, single-cycle vertex rotations, V - E + F = 2 per block)
 - connected, dist(x, a) >= 3
 - with --expect: the number of vertices and of edges
Usage: python check_graph.py B2.json [...] [--expect 218 411]"""
import limits  # noqa
import json, sys
from collections import defaultdict, deque
from itertools import combinations


def adjacency(V, E):
    A = {v: set() for v in V}
    for u, v in E:
        A[u].add(v); A[v].add(u)
    return A


def c4_common_nbrs(V, A):
    for u, v in combinations(V, 2):
        if len(A[u] & A[v]) >= 2:
            return (u, v, sorted(A[u] & A[v])[:2])
    return None


def c4_edge_scan(A):
    # a 4-cycle u-v-w-s-u exists iff for some edge uv: s in N(u)-v, w in N(v)-u, w != s, s ~ w
    for u in A:
        for v in A[u]:
            for s in A[u] - {v}:
                for w in (A[v] - {u}) & A[s]:
                    if w != s:
                        return (u, v, w, s)
    return None


def blocks(A):
    """Biconnected components as edge lists (iterative Tarjan)."""
    disc, low, out, st, t = {}, {}, [], [], [0]
    for r in A:
        if r in disc:
            continue
        disc[r] = low[r] = t[0]; t[0] += 1
        stack = [(r, None, iter(sorted(A[r])))]
        while stack:
            u, p, it = stack[-1]
            pushed = False
            for w in it:
                if w == p:
                    continue
                if w not in disc:
                    disc[w] = low[w] = t[0]; t[0] += 1; st.append((u, w))
                    stack.append((w, u, iter(sorted(A[w])))); pushed = True
                    break
                elif disc[w] < disc[u]:
                    low[u] = min(low[u], disc[w]); st.append((u, w))
            if pushed:
                continue
            stack.pop()
            if p is not None:
                low[p] = min(low[p], low[u])
                if low[u] >= disc[p]:
                    comp = []
                    while True:
                        e = st.pop(); comp.append(e)
                        if e == (p, u):
                            break
                    out.append(comp)
    return out


def first_cycle(A):
    r = min(A); par = {r: None}; depth = {r: 0}; stack = [r]
    while stack:
        u = stack.pop()
        for w in sorted(A[u]):
            if w == par[u]:
                continue
            if w in par:
                pu, pw = [u], [w]
                while pu[-1] != pw[-1]:
                    if depth[pu[-1]] >= depth[pw[-1]]:
                        pu.append(par[pu[-1]])
                    else:
                        pw.append(par[pw[-1]])
                return pu + pw[-2::-1]
            par[w] = u; depth[w] = depth[u] + 1; stack.append(w)
    return None


def dmp(Eb):
    """Embed a 2-connected graph; returns faces (vertex cycles) or None if nonplanar."""
    A = defaultdict(set)
    for u, v in Eb:
        A[u].add(v); A[v].add(u)
    cyc = first_cycle(A)
    HV = set(cyc)
    HE = {frozenset((cyc[i], cyc[(i + 1) % len(cyc)])) for i in range(len(cyc))}
    faces = [list(cyc), list(cyc)]
    allE = {frozenset(e) for e in Eb}
    while HE != allE:
        frags = []
        for e in sorted(allE - HE, key=sorted):
            u, v = sorted(e)
            if u in HV and v in HV:
                frags.append(({u, v}, [u, v]))
        seen = set()
        for s in sorted(A):
            if s in HV or s in seen:
                continue
            comp = {s}; dq = deque([s]); seen.add(s)
            while dq:
                u = dq.popleft()
                for w in A[u]:
                    if w not in HV and w not in seen:
                        seen.add(w); comp.add(w); dq.append(w)
            att = {w for u in comp for w in A[u] if w in HV}
            frags.append((att, comp))
        best = None
        for att, body in frags:
            adm = [i for i, f in enumerate(faces) if att <= set(f)]
            if not adm:
                return None
            if best is None or len(adm) < len(best[2]):
                best = (att, body, adm)
            if len(adm) == 1:
                break
        att, body, adm = best
        if isinstance(body, list):
            path = body
        else:
            u = min(att); prev = {}; dq = deque()
            for w in sorted(A[u]):
                if w in body:
                    prev[w] = u; dq.append(w)
            end = None
            while dq and end is None:
                c = dq.popleft()
                for w in sorted(A[c]):
                    if w in body and w not in prev:
                        prev[w] = c; dq.append(w)
                    elif w in HV and w != u:
                        end = (w, c); break
            v, c = end; path = [v, c]
            while path[-1] != u:
                path.append(prev[path[-1]])
            path.reverse()
        u, v = path[0], path[-1]; interior = path[1:-1]
        f = faces.pop(adm[0]); i, j = f.index(u), f.index(v); n = len(f)

        def seg(s, t):
            return [f[(s + k) % n] for k in range((t - s) % n + 1)]
        faces += [seg(i, j) + interior[::-1], seg(j, i) + interior]
        HV.update(interior)
        HE.update(frozenset((path[k], path[k + 1])) for k in range(len(path) - 1))
    return faces


def validate_embedding(Eb, faces):
    """Certificate check: the faces glue into a sphere."""
    Vb = {w for e in Eb for w in e}; Es = {frozenset(e) for e in Eb}
    sides = defaultdict(int); corners = defaultdict(list)
    for f in faces:
        n = len(f)
        for k in range(n):
            a, b, c = f[k - 1], f[k], f[(k + 1) % n]
            if frozenset((b, c)) not in Es:
                return "non-edge on face"
            sides[frozenset((b, c))] += 1; corners[b].append((a, c))
    if len(sides) != len(Es) or any(sides[e] != 2 for e in Es):
        return "edge side count"
    for v, cs in corners.items():
        G = defaultdict(list)
        for a, c in cs:
            G[a].append(c); G[c].append(a)
        if any(len(G[w]) != 2 for w in G):
            return f"rotation at {v}"
        s = next(iter(G)); seen = {s}; dq = [s]
        while dq:
            for w in G[dq.pop()]:
                if w not in seen:
                    seen.add(w); dq.append(w)
        if len(seen) != len(G):
            return f"pinched at {v}"
    if len(Vb) - len(Es) + len(faces) != 2:
        return "Euler"
    return "ok"


def planar(V, E):
    A = adjacency(V, E); nb = 0
    for comp in blocks(A):
        nb += 1
        if len(comp) == 1:
            continue
        faces = dmp(comp)
        if faces is None:
            return False, "nonplanar block"
        st = validate_embedding(comp, faces)
        if st != "ok":
            return False, "certificate failed: " + st
    return True, f"{nb} blocks, every block embedding certified"


APEX = "~APEX"  # the name of the added vertex; a graph that uses it itself is refused


def main(fn, expect=None):
    g = json.load(open(fn)); V, E, x, a = g["vertices"], [tuple(e) for e in g["edges"]], g["x"], g["a"]
    ok = True
    loops = [e for e in E if e[0] == e[1]]; dup = len(E) - len({frozenset(e) for e in E})
    print(f"B_{g['j']}: |V|={len(V)} |E|={len(E)} loops={len(loops)} duplicate edges={dup}")
    ok &= not loops and not dup
    names = set(V)
    if len(names) != len(V) or APEX in names or not {x, a} <= names or not {w for e in E for w in e} <= names:
        print(f"  VERTEX LIST INVALID: a name twice, the reserved name {APEX}, or x, a or the end of an edge missing")
        return False
    if expect and (len(V), len(E)) != expect:
        print(f"  NOT THE PUBLISHED SIZE: expected {expect[0]} vertices and {expect[1]} edges"); ok = False
    A = adjacency(V, E)
    r1, r2 = c4_common_nbrs(V, A), c4_edge_scan(A)
    print(f"  C4 witness (common-neighbour pairs): {r1};  C4 witness (edge scan): {r2}")
    ok &= r1 is None and r2 is None
    p = planar(V, E); print("  G planar:", p); ok &= p[0]
    Vx = [v for v in V if v != x]; Ex = [e for e in E if x not in e]
    p = planar(Vx + [APEX], Ex + [(APEX, v) for v in Vx])
    print("  (G-x)+apex planar  => G-x outerplanar:", p); ok &= p[0]
    p = planar(V, E + [(x, a)]); print("  G+xa planar  => x,a cofacial in a plane embedding:", p); ok &= p[0]
    dist = {x: 0}; dq = deque([x])
    while dq:
        u = dq.popleft()
        for w in A[u]:
            if w not in dist:
                dist[w] = dist[u] + 1; dq.append(w)
    print(f"  connected={len(dist) == len(V)} dist(x,a)={dist.get(a)}"); ok &= len(dist) == len(V) and dist.get(a, 0) >= 3
    bl = blocks(adjacency(Vx, Ex)); sizes = sorted((len({w for e in c for w in e}) for c in bl), reverse=True)
    print(f"  blocks of G-x: {len(bl)}; vertex counts, largest first: {sizes[:6]} ...")
    print("  ALL STRUCTURAL CHECKS PASS" if ok else "  STRUCTURAL CHECK FAILURE")
    return ok


if __name__ == "__main__":
    args = sys.argv[1:]; expect = None
    if "--expect" in args:
        i = args.index("--expect"); expect = tuple(int(n) for n in args[i + 1:i + 3]); del args[i:i + 3]
        if len(expect) != 2:
            sys.exit("--expect needs two numbers: the vertices and the edges")
    if not args:
        sys.exit("usage: python check_graph.py GRAPH.json [...] [--expect VERTICES EDGES]")
    results = [main(fn, expect) for fn in args]  # every graph is checked; any failure exits 1
    sys.exit(0 if all(results) else 1)
