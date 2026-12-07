"""Check that A234963(28113) = 0.

For n = 28113 and every k with 0 < k, m = n - k > 2, put N = sigma(k) + phi(m)/2.
The number in the conjecture is C(2N, N) - 1.  data/certs.txt lists every N that occurs, with a reason:
    N factor p   : the prime p divides C(2N, N) - 1 (and is smaller than it)
    N fermat     : 2^(B-1) != 1 mod B for B = C(2N, N) - 1, so B is composite

python check.py            recomputes the N from the definition, checks the list is exactly those N,
                           and checks every factor (plain Python, about 6 minutes)
python check.py --fermat   also repeats the 5964 Fermat tests (needs gmpy2, about 15 core-hours)
"""
import os, sys, math

n = 28113

def sigma_phi(limit):
    sig = [0] * (limit + 1); phi = list(range(limit + 1))
    for d in range(1, limit + 1):
        for j in range(d, limit + 1, d): sig[j] += d
    for i in range(2, limit + 1):
        if phi[i] == i:
            for j in range(i, limit + 1, i): phi[j] -= phi[j] // i
    return sig, phi

def is_prime(p):
    return p > 1 and all(p % d for d in range(2, math.isqrt(p) + 1))

sig, phi = sigma_phi(n)
need = set()
for k in range(1, n - 2):
    m = n - k
    assert m > 2 and phi[m] % 2 == 0
    need.add(sig[k] + phi[m] // 2)

rows = [l.split() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'certs.txt')) if l.strip()]
assert {int(r[0]) for r in rows} == need and len(rows) == len(need), "list does not match the definition"
print(len(need), "distinct N, from", min(need), "to", max(need))

nf = 0; fermat = []
for r in rows:
    N = int(r[0])
    if r[1] == 'factor':
        p = int(r[2]); B = math.comb(2 * N, N) - 1
        assert is_prime(p) and p < B and B % p == 0, r
        nf += 1
    else:
        assert r[1] == 'fermat'; fermat.append(N)
print(nf, "prime factors checked;", len(fermat), "numbers rest on Fermat tests")

if '--fermat' in sys.argv:
    import gmpy2
    for i, N in enumerate(fermat):
        B = gmpy2.mpz(math.comb(2 * N, N) - 1)
        assert gmpy2.powmod(2, B - 1, B) != 1, N
        if i % 100 == 0: print(i, "of", len(fermat), flush=True)
    print("all Fermat tests fail: every number is composite")
