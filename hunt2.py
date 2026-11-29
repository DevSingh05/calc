"""Cached hunt: like hunt.py, but remembers results across n.

The value tested depends only on the exponent pair (x, y), and the same pairs come up for many n.
A pair known to give a prime settles every n that contains it with no test at all; a pair known
composite is never tested again.  For each n: (1) if a known-prime pair is a candidate -> ok;
(2) otherwise sieve, drop known composites and algebraic composites, and test the rest smallest
first, in parallel batches, until one is prime.  No prime -> ZERO (candidate counterexample, to be
verified independently).  Known-prime pairs are appended to hunt/<TASK>.primes and reloaded.

usage: hunt2.py TASK N0 N1 [NPROC] [P]
"""
import sys, math, time, os
import numpy as np, gmpy2
from multiprocessing import Pool
import search, rank

def prp(args):
    a, kind, x, y = args
    if kind == "sum": v = gmpy2.mpz(a) ** x + gmpy2.mpz(a) ** y - 1
    elif kind == "mul+": v = gmpy2.mpz(2) ** x * (gmpy2.mpz(2) ** y - 1) + 1
    else: v = gmpy2.mpz(2) ** x * (gmpy2.mpz(2) ** y - 1) - 1
    return x, y, bool(gmpy2.is_prime(v, 4))

def algebraic(kind, x, y):
    # t + t^5 - 1 = (t^2 - t + 1)(t^3 + t^2 - 1): a^x + a^y - 1 is composite when {x/g, y/g} = {1, 5} mod 6
    if kind != "sum" or x == 0 or y == 0: return False
    g = math.gcd(x, y)
    return {(x // g) % 6, (y // g) % 6} == {1, 5} and max(x, y) // g > 5

if __name__ == "__main__":
    name, n0, n1 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    nproc = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    P = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    a, kind = rank.SPEC[name]
    f, cands, _ = search.tasks(n1)[name]
    pfile = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hunt", name + ".primes")
    primes, comp = set(), set()
    if os.path.exists(pfile):
        for l in open(pfile):
            p = l.split()
            if len(p) == 2: primes.add((int(p[0]), int(p[1])))
    pout = open(pfile, "a")
    t0, tests, free = time.time(), 0, 0
    print(f"# {name} cached hunt {n0}..{n1} nproc={nproc} known_primes={len(primes)}", flush=True)
    with Pool(nproc) as pool:
        for n in range(n0, n1):
            cs = sorted(set(cands(n)))
            if any(c in primes for c in cs): free += 1
            else:
                xy = np.array(cs, dtype=np.int64); x, y = xy[:, 0], xy[:, 1]
                alive = np.ones(len(xy), dtype=bool)
                for p, o, pw in rank.tables(a, P, n1):
                    tx, ty = pw[x % o], pw[y % o]
                    if kind == "sum": v = (tx + ty - 1) % p
                    elif kind == "mul+": v = (tx * (ty - 1) + 1) % p
                    else: v = (tx * (ty - 1) - 1) % p
                    alive &= v != 0
                size = (np.maximum(x, y) if kind == "sum" else x + y).astype(float) * math.log(a)
                alive |= size < 4 * math.log(P)
                idx = np.nonzero(alive)[0]; idx = idx[np.argsort(size[idx], kind="stable")]
                todo = [(int(x[i]), int(y[i])) for i in idx]
                todo = [c for c in todo if c not in comp and not algebraic(kind, *c)]
                hit, B = None, nproc * 2
                for s in range(0, len(todo), B):
                    for xx, yy, r in pool.imap(prp, [(a, kind, c[0], c[1]) for c in todo[s:s + B]]):
                        tests += 1
                        if r:
                            if (xx, yy) not in primes: primes.add((xx, yy)); pout.write(f"{xx} {yy}\n"); pout.flush()
                            hit = hit or (xx, yy)
                        else: comp.add((xx, yy))
                    if hit: break
                if hit is None:
                    print(f"ZERO {name} n={n} survivors_all_composite={len(idx)}", flush=True)
            if n % 250 == 0:
                print(f"# {name} n={n} free={free} prp={tests} primes={len(primes)} comp={len(comp)} t={time.time()-t0:.0f}s", flush=True)
