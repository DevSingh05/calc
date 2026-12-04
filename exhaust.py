"""Exhaust one n of a hunt task: test every candidate, record why each is composite.

usage: exhaust.py TASK N SHARDS J OUT   -> tests candidates number J, J+SHARDS, ... (sorted by size)
Each output line is "x y f": f = a prime factor below 2^20 of the number, f = 0 if it failed a strong
probable-prime test (so it is certainly composite), f = 1 if it is a probable prime, f = -1 if it has the
algebraic factorisation used in hunt2.  The last line is "END count".  Only 'sum' tasks (a^x + a^y - 1).
"""
import sys, math, gmpy2
from gmpy2 import mpz
from multiprocessing import Pool
import search, rank, hunt2

def small_primes(hi=1 << 20):
    s = bytearray([1]) * hi; out = []
    for i in range(2, hi):
        if s[i]:
            out.append(i)
            if i * i < hi: s[i*i::i] = bytearray(len(s[i*i::i]))
    return out

CH = None
def test(args):
    global CH
    a, x, y = args
    if hunt2.algebraic("sum", x, y): return x, y, -1
    if max(x, y) * math.log2(a) < 70:
        v = mpz(a) ** x + mpz(a) ** y - 1
        return x, y, (1 if gmpy2.is_prime(v) else 0)
    if CH is None:
        CH = []; cur = mpz(1); grp = []
        for p in small_primes():
            cur *= p; grp.append(p)
            if cur.bit_length() > 4000: CH.append((cur, grp)); cur = mpz(1); grp = []
        CH.append((cur, grp))
    for M, grp in CH:
        r = (gmpy2.powmod(a, x, M) + gmpy2.powmod(a, y, M) - 1) % M
        if gmpy2.gcd(r, M) != 1:
            for p in grp:
                if r % p == 0: return x, y, p
    v = mpz(a) ** x + mpz(a) ** y - 1
    return x, y, (1 if gmpy2.is_strong_prp(v, 3) and gmpy2.is_prime(v) else 0)

if __name__ == "__main__":
    name, n, S, j, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    a, kind = rank.SPEC[name]; assert kind == "sum"
    f, cands, _ = search.tasks(n + 1)[name]
    cs = sorted(set(cands(n)), key=lambda c: (max(c), min(c)))
    mine = cs[j::S]
    try: done = {tuple(map(int, l.split()[:2])) for l in open(out) if len(l.split()) == 3}
    except FileNotFoundError: done = set()
    mine = [c for c in mine if c not in done]
    with Pool() as pool, open(out, "a") as fo:
        for x, y, r in pool.imap_unordered(test, [(a, x, y) for x, y in mine], chunksize=4):
            fo.write(f"{x} {y} {r}\n"); fo.flush()
            if r == 1: print(f"PRIME {name} n={n} x={x} y={y}", flush=True)
        fo.write(f"END {len(cs[j::S])}\n")
    print("SHARD COMPLETE", n, S, j)
