"""Rank n by the expected number of prime witnesses E(n), without any primality test.

For each n, sieve every candidate value by all primes below P (pure modular arithmetic) and sum
e^gamma ln(P) / ln(value) over the survivors.  A zero at n has probability about exp(-E(n)), so
the n with the smallest E(n) are the ones worth the expensive primality tests.

usage: rank.py TASK N0 N1 [P]   ->  prints "n E survivors" per line
"""
import sys, math
import numpy as np
from multiprocessing import Pool
from sympy import totient, primerange
import search

SPEC = {}   # task -> (base, kind) ; kind 'sum': a^x + a^y - 1 ; 'mul+': 2^x (2^y - 1) + 1 ; 'mul-': ... - 1
for a in (2, 3, 4): SPEC[f"A234337_a{a}"] = (a, "sum")
for a in range(2, 9): SPEC[f"A234359_a{a}"] = (a, "sum")
SPEC["A234309_i"] = SPEC["A234309_ii"] = (2, "sum")
SPEC["A234388_i"], SPEC["A234388_ii"] = (2, "mul+"), (2, "mul-")

_tab = {}
def tables(a, P, NMAX):
    key = (a, P)
    if key not in _tab:
        out = []
        for p in primerange(2, P):
            p = int(p)
            if a % p == 0: continue
            o, v = 1, a % p
            while v != 1: v = v * a % p; o += 1
            pw = np.empty(o, dtype=np.int64); v = 1
            for j in range(o): pw[j] = v; v = v * a % p
            out.append((p, o, pw))
        _tab[key] = out
    return _tab[key]

def E(args):
    name, n, P = args
    a, kind = SPEC[name]
    f, cands, n0 = search.tasks(n)[name]
    xy = np.array(sorted(set(cands(n))), dtype=np.int64)
    x, y = xy[:, 0], xy[:, 1]
    alive = np.ones(len(xy), dtype=bool)
    for p, o, pw in tables(a, P, n):
        tx, ty = pw[x % o], pw[y % o]
        if kind == "sum": v = (tx + ty - 1) % p
        elif kind == "mul+": v = (tx * (ty - 1) + 1) % p
        else: v = (tx * (ty - 1) - 1) % p
        alive &= v != 0
    size = (np.maximum(x, y) if kind == "sum" else x + y).astype(float) * math.log(a)
    size = np.maximum(size, 3.0)
    return n, float(1.781 * math.log(P) * np.sum(1.0 / size[alive])), int(alive.sum())

if __name__ == "__main__":
    name, n0, n1 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    P = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
    with Pool(14) as p:
        for n, e, s in p.imap(E, [(name, n, P) for n in range(n0, n1)], chunksize=8):
            print(n, f"{e:.2f}", s, flush=True)
