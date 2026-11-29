"""Search for a perfect 2-burst-correcting code of redundancy r over F_q with a SAT solver.

Geometric form: points P_1..P_n of PG(r-1,q) such that the lines P_iP_{i+1} cover every
point, and two of these lines meet only when consecutive (in the shared P). Model: pick
a set of lines; every point lies on 1 or 2 picked lines ("junction" if 2); a picked line
has at most 2 junctions; at most 2 picked lines have fewer than 2 junctions. That forces
one path plus possibly cycles; cycles are cut lazily.
Usage: sat.py q r [seed] [time_limit_s]
"""
import sys, time, itertools, random
from pysat.solvers import Cadical153

q, r = int(sys.argv[1]), int(sys.argv[2])
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
tlimit = float(sys.argv[4]) if len(sys.argv) > 4 else 1e18

# field tables (prime q, or q = 4)
if q == 4:
    add = [[a ^ b for b in range(4)] for a in range(4)]
    mt = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
else:
    add = [[(a + b) % q for b in range(q)] for a in range(q)]
    mt = [[(a * b) % q for b in range(q)] for a in range(q)]
inv = {a: b for a in range(1, q) for b in range(1, q) if mt[a][b] == 1}

def norm(v):
    for x in v:
        if x:
            s = inv[x]
            return tuple(mt[s][y] for y in v)
pts = sorted({norm(v) for v in itertools.product(range(q), repeat=r) if any(v)})
pid = {p: i for i, p in enumerate(pts)}
N = len(pts)
n = (N - 1) // q + 1
lines = {}
for i in range(N):
    for j in range(i + 1, N):
        a, b = pts[i], pts[j]
        L = {i, j}
        for c in range(1, q):
            L.add(pid[norm(tuple(add[x][mt[c][y]] for x, y in zip(a, b)))])
        lines.setdefault(frozenset(L), None)
lines = [sorted(L) for L in lines]
random.Random(seed).shuffle(lines)
M = len(lines)
thru = [[] for _ in range(N)]
for li, L in enumerate(lines):
    for p in L:
        thru[p].append(li)
print(f"q={q} r={r}: {N} points, {M} lines, need n={n} columns ({n-1} lines)", flush=True)

nv = 0
def new():
    global nv; nv += 1; return nv
X = [new() for _ in range(M)]
S = Cadical153()
def counter(vs, exact_j=True):
    """sequential counter, at most 2; returns literal 'at least 2' (exact)."""
    s1 = s2 = None
    for x in vs:
        t1, t2 = new(), new()
        if s1 is None:
            S.add_clause([-x, t1]); S.add_clause([-t1, x]); S.add_clause([-t2])
        else:
            S.add_clause([-x, t1]); S.add_clause([-s1, t1]); S.add_clause([-t1, x, s1])
            S.add_clause([-x, -s1, t2]); S.add_clause([-s2, t2])
            S.add_clause([-t2, s2, x]); S.add_clause([-t2, s2, s1])
            S.add_clause([-x, -s2])
        s1, s2 = t1, t2
    return s1, s2
J = []
for p in range(N):
    ge1, ge2 = counter([X[l] for l in thru[p]])
    S.add_clause([ge1])
    J.append(ge2)
E = []
for li, L in enumerate(lines):
    for T in itertools.combinations(L, 3):
        S.add_clause([-X[li]] + [-J[p] for p in T])
    e = new(); E.append(e)
    for T in itertools.combinations(L, len(L) - 1):
        S.add_clause([-X[li], e] + [J[p] for p in T])
counter(E)
S.add_clause([X[0]])
if len(sys.argv) > 5:  # optional random phases (slower in tests)
    rg = random.Random(seed * 7919)
    S.set_phases([x if rg.random() < 0.5 else -x for x in X])

t0 = time.time(); cuts = 0
while True:
    if time.time() - t0 > tlimit:
        print("TIMEOUT", cuts, "cuts"); sys.exit(2)
    if not S.solve():
        print(f"UNSAT after {cuts} cuts, {time.time()-t0:.1f}s"); sys.exit(1)
    m = S.get_model()
    sel = [li for li in range(M) if m[X[li] - 1] > 0]
    cov = {}
    for li in sel:
        for p in lines[li]:
            cov.setdefault(p, []).append(li)
    adj = {li: [] for li in sel}
    for p, ls in cov.items():
        if len(ls) == 2:
            adj[ls[0]].append((ls[1], p)); adj[ls[1]].append((ls[0], p))
    seen, comps = set(), []
    for li in sel:
        if li in seen: continue
        comp, st = [], [li]; seen.add(li)
        while st:
            u = st.pop(); comp.append(u)
            for v, _ in adj[u]:
                if v not in seen: seen.add(v); st.append(v)
        comps.append(comp)
    if len(comps) == 1:
        break
    for comp in comps:
        if all(len(adj[u]) == 2 for u in comp):
            S.add_clause([-X[u] for u in comp]); cuts += 1
    if cuts % 50 == 0:
        print(f"  {cuts} cuts, {len(sel)} lines, {len(comps)} components, {time.time()-t0:.0f}s", flush=True)

# order the path and output the columns
ends = [u for u in sel if len(adj[u]) == 1]
u, prev, chain = ends[0], None, []
first = [p for p in lines[u] if len(cov[p]) == 1][0]
chain.append(first)
while True:
    nxt = [(v, p) for v, p in adj[u] if v != prev]
    if not nxt:
        chain.append([p for p in lines[u] if len(cov[p]) == 1 and p != chain[-1] and p != first][0] if len(sel) > 1 else None)
        break
    v, p = nxt[0]; chain.append(p); prev, u = u, v
cols = [pts[p] for p in chain]
print(f"FOUND n={len(cols)} after {cuts} cuts, {time.time()-t0:.1f}s")
print("COLUMNS", cols)
