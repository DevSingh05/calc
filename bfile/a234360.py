"""b-file helper for OEIS A234360: a(n) = #{0<k<n : (k+1)^phi(n-k) + k is prime}.

The number tested depends only on (k, e) with e = phi(n-k), so each distinct pair is tested once.
Usage: python a234360.py NMAX MOD RES OUTFILE [DONEFILE] -> for each k = RES mod MOD writes "k e" per (probable) prime, then "DONE k"
       python a234360.py NMAX assemble FILES...  -> prints the b-file
Primality: trial division by primes < 2^20 (< 2^26 for numbers over 30000 bits), via gcd, then a strong base-2 test, then gmpy2.is_prime (BPSW-type) on survivors.
"""
import sys, os, math, gmpy2
from gmpy2 import mpz

def phis(n):
    p = list(range(n + 1))
    for i in range(2, n + 1):
        if p[i] == i:
            for j in range(i, n + 1, i): p[j] -= p[j] // i
    return p

def chunks(lo=2, hi=1 << 20, bits=4000):
    """Products of the primes in [lo, hi), each about `bits` bits long."""
    sieve = bytearray([1]) * hi; out = []; cur = mpz(1)
    for i in range(2, hi):
        if sieve[i]:
            if i * i < hi: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
            if i < lo: continue
            cur *= i
            if cur.bit_length() > bits: out.append(cur); cur = mpz(1)
    out.append(cur); return out

CH = CH2 = None
def is_p(k, e):
    """Trial division below 2^20 always; below 2^26 too when the number is big enough for that to pay."""
    global CH, CH2
    if CH is None: CH = chunks()
    b = k + 1
    if e * math.log2(b) < 64:
        return gmpy2.is_prime(mpz(b) ** e + k)
    for M in CH:
        if gmpy2.gcd(gmpy2.powmod(b, e, M) + k, M) != 1: return False
    if e * math.log2(b) > 30000:
        if CH2 is None: CH2 = chunks(1 << 20, 1 << 26)
        for M in CH2:
            if gmpy2.gcd(gmpy2.powmod(b, e, M) + k, M) != 1: return False
    N = mpz(b) ** e + k
    return gmpy2.is_strong_prp(N, 2) and gmpy2.is_prime(N)

def one(args):
    nmax, k = args
    ph = phis(nmax)
    es = sorted({ph[m] for m in range(1, nmax - k + 1)})
    return k, [e for e in es if is_p(k, e)]

def work(nmax, mod, res, out, donefile=None):
    """All k = res (mod `mod`), 1 <= k < nmax, skipping k already listed as DONE in donefile. Resumable per k."""
    from multiprocessing import Pool
    done = set()
    if donefile:
        try: done = {int(l.split()[1]) for l in open(donefile) if l.startswith('DONE')}
        except FileNotFoundError: pass
    ks = [k for k in range(1, nmax) if k % mod == res and k not in done]
    ks.sort(key=lambda k: -min(k, nmax - k))          # heaviest first is not needed; just mix
    with Pool(int(os.environ.get("NP", 0)) or None) as pool, open(out, "a") as f:
        for k, es in pool.imap_unordered(one, [(nmax, k) for k in ks]):
            for e in es: f.write(f"{k} {e}\n")
            f.write(f"DONE {k}\n"); f.flush()
    print("SHARD COMPLETE", mod, res, len(ks))

def assemble(nmax, files):
    ph = phis(nmax); P = set(); done = set()
    for fn in files:
        for line in open(fn):
            a = line.split()
            if not a: continue
            if a[0] == 'DONE': done.add(int(a[1]))
            else: P.add((int(a[0]), int(a[1])))
    missing = [k for k in range(1, nmax) if k not in done]
    assert not missing, f"{len(missing)} values of k not finished, e.g. {missing[:5]}"
    for n in range(1, nmax + 1):
        print(n, sum((k, ph[n - k]) in P for k in range(1, n)))

if __name__ == '__main__':
    nmax = int(sys.argv[1])
    if sys.argv[2] == 'assemble': assemble(nmax, sys.argv[3:])
    else: work(nmax, int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5] if len(sys.argv) > 5 else None)
